import Canon.Jacobi.Telescoping
import Canon.Jacobi.DiagramEquivalence.Sanity
import Canon.Jacobi.ExternalVertexFiltration
import Canon.Lemmas.Jacobi.AdjacentLegsChords
import Canon.Lemmas.Jacobi.AdjacentLegsIso
import Canon.Lemmas.Jacobi.SmallDiagrams
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Tests for the telescoping map

* The telescoping map sends the empty word to `0` and a letter `U_i` to the diagram `S_i D`; on
  a product it satisfies `Γ_D(U U') = Γ_{U' D}(U) + Γ_D(U')`. The value on a word of length `μ`
  is a sum of `μ` diagrams, each with one external vertex less than `D`, and the diagrams that
  they present, on a directed line or on a circle, give an element of the subspace `D_n` of the
  filtration by the number of external vertices. It does not depend
  on the names of the vertices of `D`.
* The telescoping sum: the value on a word differs from `D - π D` by a combination of STU
  relations among linear diagrams with no more external vertices than `D`, the equation in
  `D_k / I_k`; so in the space of diagrams on the circle its class is `D - π D` too. Here `π D`, the image of `D` under the word, has at the
  place `π j` the external vertex that `D` has at the place `j`, for the product `π` of the
  transpositions of the word, and it depends on `π` only.
* The map itself is not a function of the permutation: the word `U_i U_i` presents the identity,
  yet its value is not zero.
* Two chords side by side: the letter `U_2` gives the difference with two crossing chords, the
  class of the diagram with one trivalent vertex and three legs on the circle; the word
  `U_1 U_2` gives zero and the word `U_2 U_1` does not. For one chord, the letter `U_1` gives
  zero.
-/

noncomputable section

namespace Jacobi

namespace TelescopingSanity

open TangleSpace TangleDiagram Finsupp

/-- A diagram on a directed line goes to the class of its closure in the space of diagrams on
the circle modulo the relations. -/
def closureOf (k : Type*) [Field k] : DiagramClass SiteKind.interval → ClosedSpace k :=
  Quot.lift (of k fun _ : Unit => SiteKind.circle) fun D E h =>
    (DiagramEquivalenceSanity.of_eq_of_equivalent k (D := D) (E := E) (by
      obtain ⟨f, g, r, hp, hl⟩ := h
      exact ⟨f, g, r, hp, fun s => by
        rw [show E.legs s = (D.legs s).map g from hl s]
        exact List.IsRotated.refl _⟩)).symm

/-- The linear extension of `closureOf` to the space with basis the diagrams on the line. -/
def closureClass (k : Type*) [Field k] :
    (DiagramClass SiteKind.interval →₀ k) →ₗ[k] ClosedSpace k :=
  Finsupp.linearCombination k (closureOf k)

section general

variable (k : Type*) [Field k] (D : TangleDiagram Unit) {n : ℕ}

/-- The closure of the class of a combination of presentations is its class on the circle. -/
theorem closureClass_mapDomain (x : TangleDiagram Unit →₀ k) :
    closureClass k (Finsupp.mapDomain (DiagramClass.mk SiteKind.interval) x) =
      ClosedSpace.mk k x := by
  rw [closureClass, Finsupp.linearCombination_mapDomain]
  have h : Finsupp.linearCombination k (closureOf k ∘ DiagramClass.mk SiteKind.interval) =
      TangleSpace.mk k (fun _ : Unit => SiteKind.circle) := by
    refine Finsupp.lhom_ext fun E r => ?_
    rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one E r,
      (TangleSpace.mk k (fun _ : Unit => SiteKind.circle)).map_smul]
    rfl
  exact LinearMap.congr_fun h x

/-- The telescoping map sends the empty word to `0`. -/
theorem telescopingMap_one (hD : D.numLegs () = n + 1) : telescopingMap k D hD 1 = 0 :=
  Subtype.ext (Finsupp.mapDomain_zero (f := DiagramClass.mk SiteKind.interval))

/-- The telescoping map sends the letter `U_i` to the diagram `S_i D`, in which the external
vertices at the places `i` and `i + 1` are merged. -/
theorem telescopingMap_of (hD : D.numLegs () = n + 1) (i : Fin n) :
    (telescopingMap k D hD (FreeMonoid.of i) : DiagramClass SiteKind.interval →₀ k) =
      single (DiagramClass.mk SiteKind.interval (D.fuseAt i)) 1 :=
  (congrArg (Finsupp.mapDomain _) (add_zero _)).trans Finsupp.mapDomain_single

/-- The sum of a concatenated word: the first word is read on the image of the diagram under the
second. -/
theorem telescope_append (u v : List ℕ) :
    telescope k D (u ++ v) = telescope k (D.actWord v) u + telescope k D v := by
  induction u with
  | nil => exact (zero_add _).symm
  | cons i u ih =>
    rw [List.cons_append, telescope, ih, actWord_append, telescope, add_assoc]

/-- On a product of words, `Γ_D(U U') = Γ_{U' D}(U) + Γ_D(U')`, where `U' D` is the image of `D`
under the word `U'`. -/
theorem telescopingMap_mul (hD : D.numLegs () = n + 1) (U U' : FreeMonoid (Fin n)) :
    telescopingMap k D hD (U * U') =
      telescopingMap k (D.actWord (U'.toList.map Fin.val))
        ((D.numLegs_actWord _).trans hD) U + telescopingMap k D hD U' := by
  refine Subtype.ext ?_
  change Finsupp.mapDomain _ (telescope k D ((U * U').toList.map Fin.val)) = _
  rw [FreeMonoid.toList_mul, List.map_append, telescope_append, Finsupp.mapDomain_add]
  rfl

/-- The value of the telescoping map on a word of length `μ` is a sum of `μ` diagrams: its
coefficients add up to `μ`. -/
theorem linearCombination_telescopingMap (hD : D.numLegs () = n + 1) (U : FreeMonoid (Fin n)) :
    Finsupp.linearCombination k (fun _ : DiagramClass SiteKind.interval => (1 : k))
      (telescopingMap k D hD U : DiagramClass SiteKind.interval →₀ k) =
        (U.toList.length : k) := by
  change Finsupp.linearCombination k (fun _ : DiagramClass SiteKind.interval => (1 : k))
    (Finsupp.mapDomain _ (telescope k D (U.toList.map Fin.val))) = _
  rw [Finsupp.linearCombination_mapDomain]
  change Finsupp.linearCombination k (fun _ : TangleDiagram Unit => (1 : k))
    (telescope k D (U.toList.map Fin.val)) = _
  induction U.toList with
  | nil => simp [telescope]
  | cons i w ih =>
    rw [List.map_cons, telescope, map_add, ih, Finsupp.linearCombination_single, one_smul,
      List.length_cons, Nat.cast_succ, add_comm]

/-- Every diagram in the sum of a word has exactly `n` legs, one less than `D`. -/
theorem numLegs_eq_of_mem_support_telescope (hD : D.numLegs () = n + 1) (w : List (Fin n))
    (E : TangleDiagram Unit) (hE : E ∈ (telescope k D (w.map Fin.val)).support) :
    E.numLegs () = n := by
  classical
  induction w with
  | nil => simp [telescope] at hE
  | cons i w ih =>
    rw [List.map_cons, telescope] at hE
    rcases Finset.mem_union.mp (Finsupp.support_add hE) with h | h
    · have hE' : E = (D.actWord (w.map Fin.val)).fuseAt i :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      have h1 : (D.actWord (w.map Fin.val)).numLegs () = n + 1 :=
        (D.numLegs_actWord _).trans hD
      have h2 := (D.actWord (w.map Fin.val)).numLegs_fuseAt (i := i)
        (h1 ▸ Nat.succ_lt_succ i.2)
      rw [hE']
      exact Nat.succ_injective (h2.trans h1)
    · exact ih h

/-- Every diagram in the sum of a word has one trivalent vertex more than `D`. -/
theorem card_V_eq_of_mem_support_telescope (hD : D.numLegs () = n + 1) (w : List (Fin n))
    (E : TangleDiagram Unit) (hE : E ∈ (telescope k D (w.map Fin.val)).support) :
    Fintype.card E.V = Fintype.card D.V + 1 := by
  classical
  induction w with
  | nil => simp [telescope] at hE
  | cons i w ih =>
    rw [List.map_cons, telescope] at hE
    rcases Finset.mem_union.mp (Finsupp.support_add hE) with h | h
    · have hE' : E = (D.actWord (w.map Fin.val)).fuseAt i :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset h)
      have h1 : (D.actWord (w.map Fin.val)).numLegs () = n + 1 :=
        (D.numLegs_actWord _).trans hD
      rw [hE', card_V_fuseAt _ (h1 ▸ Nat.succ_lt_succ i.2), card_V_actWord]
    · exact ih h

/-- Every diagram in the value of the telescoping map has exactly `n` external vertices, one
less than `D`, and one trivalent vertex more than `D`: it is an `S` term of an STU relation,
with two external vertices of a diagram merged at a new trivalent vertex. -/
theorem card_V_eq_of_mem_support (hD : D.numLegs () = n + 1) (U : FreeMonoid (Fin n))
    (x : DiagramClass SiteKind.interval)
    (hx : x ∈ (telescopingMap k D hD U : DiagramClass SiteKind.interval →₀ k).support) :
    ∃ E : TangleDiagram Unit, DiagramClass.mk SiteKind.interval E = x ∧
      Fintype.card E.V = Fintype.card D.V + 1 := by
  classical
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  exact ⟨E, rfl, card_V_eq_of_mem_support_telescope k D hD U.toList E hE⟩

/-- Every diagram in the value of the telescoping map has exactly `n` external vertices, one
less than `D`. -/
theorem numLegs_eq_of_mem_support (hD : D.numLegs () = n + 1) (U : FreeMonoid (Fin n))
    (x : DiagramClass SiteKind.interval)
    (hx : x ∈ (telescopingMap k D hD U : DiagramClass SiteKind.interval →₀ k).support) :
    ∃ E : TangleDiagram Unit, DiagramClass.mk SiteKind.interval E = x ∧ E.numLegs () = n := by
  classical
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  exact ⟨E, rfl, numLegs_eq_of_mem_support_telescope k D hD U.toList E hE⟩

/-- The sums of a word for two presentations of one diagram on a directed line present the same
combination of diagrams. -/
theorem mapDomain_telescope_eq_of_iso {D E : TangleDiagram Unit}
    (h : Iso (fun _ => SiteKind.interval) D E) (w : List ℕ) :
    Finsupp.mapDomain (DiagramClass.mk SiteKind.interval) (telescope k D w) =
      Finsupp.mapDomain (DiagramClass.mk SiteKind.interval) (telescope k E w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [telescope, telescope, Finsupp.mapDomain_add, Finsupp.mapDomain_add, ih,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    congr 2
    exact Quot.sound
      (DiagramEquivalenceSanity.equivalent_of_iso (iso_fuseAt (iso_actWord h w) i))

/-- The names of the vertices do not matter. Two presentations `D` and `E` of one diagram on a
directed line, identified by bijections of their trivalent vertices and of their legs that carry
the graph to the graph and the list of the legs to the list of the legs, have the same value in
the space freely spanned by the diagrams themselves: the telescoping map is well defined on the
diagrams with labelled external vertices. -/
theorem telescopingMap_eq_of_iso {D E : TangleDiagram Unit}
    (h : Iso (fun _ => SiteKind.interval) D E) (hD : D.numLegs () = n + 1)
    (hE : E.numLegs () = n + 1) (U : FreeMonoid (Fin n)) :
    telescopingMap k D hD U = telescopingMap k E hE U :=
  Subtype.ext (mapDomain_telescope_eq_of_iso k h _)

/-- The telescoping sum for the sum of a word, in the formal combinations. -/
theorem telescope_sub_mem_span (κ : Unit → SiteKind)
    (hκ : κ () = SiteKind.interval ∨ κ () = SiteKind.circle) (hD : D.numLegs () = n + 1)
    (w : List (Fin n)) :
    telescope k D (w.map Fin.val) -
        (single D 1 - single (D.actWord (w.map Fin.val)) 1) ∈
      Submodule.span k (TangleSpace.relators k κ ∩
        (formalLegsLE k (n + 1) : Set (TangleDiagram Unit →₀ k))) := by
  induction w with
  | nil =>
    rw [List.map_nil, actWord_nil, sub_self, telescope, sub_self]
    exact Submodule.zero_mem _
  | cons i w ih =>
    have h1 : (D.actWord (w.map Fin.val)).numLegs () = n + 1 :=
      (D.numLegs_actWord _).trans hD
    have hi : (i : ℕ) + 1 < (D.actWord (w.map Fin.val)).numLegs () :=
      h1 ▸ Nat.succ_lt_succ i.2
    have h2 := (D.actWord (w.map Fin.val)).numLegs_fuseAt hi
    have hmem : ∀ E : TangleDiagram Unit, E.numLegs () ≤ n + 1 →
        single E (1 : k) ∈ formalLegsLE k (n + 1) := fun E hE =>
      Submodule.subset_span ⟨E, hE, rfl⟩
    have hrel : single ((D.actWord (w.map Fin.val)).fuseAt i) (1 : k) -
        single (D.actWord (w.map Fin.val)) 1 +
        single ((D.actWord (w.map Fin.val)).swapAt i) 1 ∈
        Submodule.span k (TangleSpace.relators k κ ∩
          (formalLegsLE k (n + 1) : Set (TangleDiagram Unit →₀ k))) := by
      refine Submodule.subset_span ⟨fuseAt_sub_add_swapAt_mem_relators hκ _ hi, ?_⟩
      refine Submodule.add_mem _ (Submodule.sub_mem _ (hmem _ ?_) (hmem _ ?_)) (hmem _ ?_)
      · omega
      · exact Nat.le_of_eq h1
      · exact Nat.le_of_eq ((numLegs_swapAt _ _).trans h1)
    have h := Submodule.add_mem _ hrel ih
    rw [List.map_cons, telescope, actWord_cons]
    refine (congrArg (· ∈ _) ?_).mp h
    abel

/-- The telescoping sum in the formal combinations: the value on a word differs from `D - π D`
by a combination of relations in which no diagram has more external vertices than `D`; the
relations used are STU relations. -/
theorem telescopingMap_sub_mem_span (hD : D.numLegs () = n + 1) (U : FreeMonoid (Fin n)) :
    telescope k D (U.toList.map Fin.val) -
        (single D 1 - single (D.actWord (U.toList.map Fin.val)) 1) ∈
      Submodule.span k (TangleSpace.relators k (fun _ : Unit => SiteKind.circle) ∩
        (formalLegsLE k (n + 1) : Set (TangleDiagram Unit →₀ k))) :=
  telescope_sub_mem_span k D _ (Or.inr rfl) hD U.toList

/-- The telescoping sum among the linear diagrams: in the space with basis the diagrams on the
directed line, `Γ_D(U)` differs from `D - π D` by a combination of relations on the line, with no
diagram having more external vertices than `D`. So `β(Γ_D(U)) = D - π D` in `D_k / I_k`, before
any closing of the line. -/
theorem telescopingMap_sub_mem_lineRelations (hD : D.numLegs () = n + 1)
    (U : FreeMonoid (Fin n)) :
    (telescopingMap k D hD U : DiagramClass SiteKind.interval →₀ k) -
        (single (DiagramClass.mk SiteKind.interval D) 1 -
          single (DiagramClass.mk SiteKind.interval (D.actWord (U.toList.map Fin.val))) 1) ∈
      (Submodule.span k (TangleSpace.relators k (fun _ : Unit => SiteKind.interval) ∩
          (formalLegsLE k (n + 1) : Set (TangleDiagram Unit →₀ k)))).map
        (Finsupp.lmapDomain k k (DiagramClass.mk SiteKind.interval)) := by
  refine Submodule.mem_map.mpr
    ⟨_, telescope_sub_mem_span k D _ (Or.inl rfl) hD U.toList, ?_⟩
  rw [map_sub, map_sub, Finsupp.lmapDomain_apply, Finsupp.lmapDomain_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

/-- The telescoping sum: in the space of diagrams on the circle the class of `Γ_D(U)` is
`D - π D`, where `π D` is the image of `D` under the word. -/
theorem mk_telescopingMap (hD : D.numLegs () = n + 1) (U : FreeMonoid (Fin n)) :
    closureClass k (telescopingMap k D hD U) =
      of k _ D - of k _ (D.actWord (U.toList.map Fin.val)) := by
  refine (closureClass_mapDomain k _).trans ?_
  have h := telescopingMap_sub_mem_span k D hD U
  have hle : Submodule.span k (TangleSpace.relators k (fun _ : Unit => SiteKind.circle) ∩
      (formalLegsLE k (n + 1) : Set (TangleDiagram Unit →₀ k))) ≤
      LinearMap.ker (TangleSpace.mk k (fun _ : Unit => SiteKind.circle)) :=
    Submodule.span_le.mpr fun x hx => mk_eq_zero_of_mem hx.1
  have h0 := hle h
  rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at h0
  exact h0

/-- The image of `D` under a word has at the place `π j` the external vertex that `D` has at the
place `j`, where `π` is the product of the transpositions `(i, i + 1)` of the letters of the
word: the image is `D` with its legs renamed, and the renamed list of legs has at the place `π j`
the leg that the list of `D` has at the place `j`. -/
theorem exists_actWord_eq_permLegs (hD' : (D.legs ()).length = n + 1) (w : List (Fin n))
    (j : Fin (n + 1)) :
    ∃ σ : Equiv.Perm D.L, D.actWord (w.map Fin.val) = D.permLegs σ ∧
      σ ((D.legs ())[((placePerm w j : Fin (n + 1)) : ℕ)]'
        (lt_of_lt_of_eq (placePerm w j).2 hD'.symm)) =
        (D.legs ())[(j : ℕ)]'(lt_of_lt_of_eq j.2 hD'.symm) := by
  refine ⟨D.legPerm (w.map Fin.val), actWord_eq_permLegs D _, ?_⟩
  rw [legPerm_getElem D hD' w (placePerm w j)]
  simp

/-- The image of a diagram under a word depends only on the permutation that the word
presents. -/
theorem actWord_eq_of_placePerm_eq (hD : D.numLegs () = n + 1) (w w' : List (Fin n))
    (h : placePerm w = placePerm w') :
    D.actWord (w.map Fin.val) = D.actWord (w'.map Fin.val) := by
  rw [actWord_eq_permLegs, actWord_eq_permLegs]
  congr 1
  ext x
  obtain ⟨s, hx⟩ := D.legs_cover x
  cases s
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < n + 1 := hD ▸ hj
  exact (legPerm_getElem D hD w ⟨j, hj'⟩).trans
    ((congrArg (fun π : Equiv.Perm (Fin (n + 1)) =>
      (D.legs ())[((π⁻¹ ⟨j, hj'⟩ : Fin (n + 1)) : ℕ)]'
        (lt_of_lt_of_eq (π⁻¹ ⟨j, hj'⟩).2 hD.symm)) h).trans
      (legPerm_getElem D hD w' ⟨j, hj'⟩).symm)

/-- In the space of diagrams on the circle, the class of the value of the telescoping map
depends only on the permutation that the word presents. -/
theorem mk_telescopingMap_eq_of_placePerm_eq (hD : D.numLegs () = n + 1)
    (U U' : FreeMonoid (Fin n))
    (h : placePerm U.toList = placePerm U'.toList) :
    closureClass k (telescopingMap k D hD U) =
      closureClass k (telescopingMap k D hD U') := by
  rw [mk_telescopingMap, mk_telescopingMap, actWord_eq_of_placePerm_eq D hD _ _ h]

/-- The telescoping map is not a function of the permutation that a word presents: the word
`U_i U_i` presents the identity, as the empty word does, but its value is a sum of two diagrams
and not zero. -/
theorem telescopingMap_of_mul_of_ne [CharZero k] (hD : D.numLegs () = n + 1) (i : Fin n) :
    placePerm [i, i] = placePerm ([] : List (Fin n)) ∧
      telescopingMap k D hD (FreeMonoid.of i * FreeMonoid.of i) ≠ telescopingMap k D hD 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [placePerm_cons, placePerm_cons, placePerm_nil, mul_one, Equiv.swap_mul_self]
  · have h1 := linearCombination_telescopingMap k D hD (FreeMonoid.of i * FreeMonoid.of i)
    rw [h, telescopingMap_one, ZeroMemClass.coe_zero] at h1
    have h2 : ((FreeMonoid.of i * FreeMonoid.of i).toList.length : k) = 2 := by
      rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append, List.length_singleton]
      norm_num
    rw [h2] at h1
    exact two_ne_zero (h1.symm.trans (map_zero _))

end general

section examples

open SmallDiagram

/-- Two chords side by side, with ends at the places `0, 1, 2, 3`: the letter `U_2`, which
exchanges the ends at the places `1` and `2`, is sent to a diagram whose class on the circle is
the difference of two chords side by side and two crossing chords. -/
theorem mk_telescopingMap_parallelChords_one :
    closureClass ℚ (telescopingMap ℚ parallelChords numLegs_parallelChords (FreeMonoid.of 1)) =
      of ℚ _ parallelChords - of ℚ _ crossedChords := by
  rw [mk_telescopingMap]
  exact congrArg (of ℚ _ parallelChords - ·) of_swapAt_one_parallelChords

/-- The value on the letter `U_2` for two chords side by side is the diagram with one trivalent
vertex and three legs on the circle. -/
theorem mk_telescopingMap_parallelChords_one_eq_tripod :
    closureClass ℚ (telescopingMap ℚ parallelChords numLegs_parallelChords (FreeMonoid.of 1)) =
      of ℚ _ tripod :=
  mk_telescopingMap_parallelChords_one.trans of_tripod_eq_sub.symm

/-- For two chords side by side the word `U_1 U_2` is sent to zero on the circle: it carries
them to two nested chords, which on the circle are two chords side by side. -/
theorem mk_telescopingMap_parallelChords_zero_one :
    closureClass ℚ (telescopingMap ℚ parallelChords numLegs_parallelChords
      (FreeMonoid.of 0 * FreeMonoid.of 1)) = 0 := by
  rw [mk_telescopingMap]
  exact sub_eq_zero.mpr of_actWord_zero_one_parallelChords.symm

/-- For two chords side by side the word `U_2 U_1`, the letters of `U_1 U_2` in the other order,
is sent to the difference with two crossing chords, which is not zero. -/
theorem mk_telescopingMap_parallelChords_one_zero :
    closureClass ℚ (telescopingMap ℚ parallelChords numLegs_parallelChords
      (FreeMonoid.of 1 * FreeMonoid.of 0)) =
      of ℚ _ parallelChords - of ℚ _ crossedChords ∧
    closureClass ℚ (telescopingMap ℚ parallelChords numLegs_parallelChords
      (FreeMonoid.of 1 * FreeMonoid.of 0)) ≠ 0 := by
  have h : closureClass ℚ (telescopingMap ℚ parallelChords numLegs_parallelChords
      (FreeMonoid.of 1 * FreeMonoid.of 0)) =
      of ℚ _ parallelChords - of ℚ _ crossedChords := by
    rw [mk_telescopingMap]
    exact congrArg (of ℚ _ parallelChords - ·) of_actWord_one_zero_parallelChords
  exact ⟨h, h ▸ of_parallelChords_sub_of_crossedChords_ne_zero ℚ⟩

/-- For one chord the letter `U_1` is sent to zero on the circle: exchanging the two ends of a
chord gives the chord back, so the diagram in which the two ends are merged vanishes. -/
theorem mk_telescopingMap_strut :
    closureClass ℚ (telescopingMap ℚ strut numLegs_strut (FreeMonoid.of 0)) = 0 := by
  rw [mk_telescopingMap]
  refine sub_eq_zero.mpr (of_iso ?_)
  change Iso _ (strut.swapAt 0) strut
  rw [swapAt_of_lt strut (by decide : 0 + 1 < ([0, 1] : List (Fin 2)).length)]
  refine ⟨Equiv.refl Empty, (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)), ?_, fun s => ?_⟩
  · refine Diagram.ext fun x => ?_
    rcases x with ⟨v, i⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  · exact List.IsRotated.refl _

end examples

end TelescopingSanity

end Jacobi

end
