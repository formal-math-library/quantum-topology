/-
Tests for the space of coloured trees.
-/
import Canon.Jacobi.TreeSpace
import Canon.Jacobi.TreeMap
import Canon.Jacobi.WheelDiagram.Sanity
import Canon.Jacobi.ColouredOpenAlgebra.Sanity
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Jacobi.TreeKernel
import Canon.Lemmas.Jacobi.TreeCount
import Canon.Lemmas.Jacobi.Wheeling.ColouredWheel
import Canon.Lemmas.Jacobi.SO3Weight

/-!
# Tests for `Jacobi.treeSpace`

* `T_j(m)` has the universal property of the space of trees with `j` trivalent vertices modulo
  AS and IHX: linear maps out of it are the functions on these trees that respect the
  identification of diagrams, AS and IHX.
* It meets the span of the diagrams with a cycle in zero, so it also is the space of such trees in
  the tree-reduced quotient; it lies in the degree `j + 1`.
* A strut lies in `T_0` and in no other `T_j`, a tripod on three colours in `T_1` and in no other
  `T_j`; two struts, which form a forest, lie in no `T_j`; neither does the wheel with two spokes,
  which is connected and not zero.
* The map of trees to `H ⊗ L(H)` sends `T_j` into the kernel of the bracket of index `j + 1`.
-/

noncomputable section

namespace Jacobi

namespace TreeSpaceSanity

open TangleSpace TangleDiagram SmallDiagram

variable {k : Type*} [CommRing k] {m j : ℕ}

/-- The class of a tree with `j` trivalent vertices lies in `T_j`. -/
theorem of_mem_treeSpace {D : TangleDiagram (Fin m)} (hD : D.IsTree)
    (hj : Fintype.card D.V = j) : of k _ D ∈ treeSpace k m j :=
  Submodule.subset_span ⟨D, hD, hj, rfl⟩

variable (k m j) in
/-- The linear map on `B(m)` that a function on trees with `j` vertices gives when it respects
the relations: it is zero on every other diagram. -/
def treeLift {M : Type*} [AddCommGroup M] [Module k M] (f : TangleDiagram (Fin m) → M)
    (hiso : ∀ D E, D.IsTree → Fintype.card D.V = j →
      TangleDiagram.Iso (fun _ : Fin m => SiteKind.asterisk) D E → f E = f D)
    (has : ∀ (D : TangleDiagram (Fin m)) (v : D.V) (i l : Fin 3), i ≠ l → D.IsTree →
      Fintype.card D.V = j → f (D.swapSlots v i l) = - f D)
    (hihx : ∀ (D : TangleDiagram (Fin m)) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w → D.IsTree →
      Fintype.card D.V = j →
        f D = f (D.ihxSwap v w 1 hD (by decide)) + f (D.ihxSwap v w 2 hD (by decide))) :
    TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k] M :=
  open Classical in
  TangleSpace.lift (fun D => if D.IsTree ∧ Fintype.card D.V = j then f D else 0)
    (fun D E h => by
      have hV : Fintype.card D.V = Fintype.card E.V := Fintype.card_congr h.choose
      by_cases hD : D.IsTree ∧ Fintype.card D.V = j
      · rw [if_pos hD, if_pos ⟨h.isTree_iff.mpr hD.1, hV ▸ hD.2⟩, hiso D E hD.1 hD.2 h]
      · rw [if_neg hD, if_neg fun hE => hD ⟨h.isTree_iff.mp hE.1, hV.trans hE.2⟩])
    (fun D v i l hil => by
      by_cases hD : D.IsTree ∧ Fintype.card D.V = j
      · rw [if_pos hD, if_pos (show (D.swapSlots v i l).IsTree ∧
          Fintype.card (D.swapSlots v i l).V = j from
            ⟨(D.isTree_swapSlots v i l).mpr hD.1, hD.2⟩), has D v i l hil hD.1 hD.2]
      · rw [if_neg hD, if_neg (show ¬ ((D.swapSlots v i l).IsTree ∧
          Fintype.card (D.swapSlots v i l).V = j) from
            fun hE => hD ⟨(D.isTree_swapSlots v i l).mp hE.1, hE.2⟩), neg_zero])
    (fun D v w hD hvw => by
      have h1 : ∀ (l : Fin 3) (hl : l ≠ 0),
          ((D.ihxSwap v w l hD hl).IsTree ∧ Fintype.card (D.ihxSwap v w l hD hl).V = j) ↔
            (D.IsTree ∧ Fintype.card D.V = j) := fun l hl =>
        and_congr (D.isTree_ihxSwap hD hvw hl) Iff.rfl
      by_cases hT : D.IsTree ∧ Fintype.card D.V = j
      · rw [if_pos hT, if_pos ((h1 1 (by decide)).mpr hT), if_pos ((h1 2 (by decide)).mpr hT),
          hihx D v w hD hvw hT.1 hT.2]
      · rw [if_neg hT, if_neg (fun hE => hT ((h1 1 (by decide)).mp hE)),
          if_neg (fun hE => hT ((h1 2 (by decide)).mp hE)), add_zero])
    (fun _ _ _ _ _ _ _ hs _ => by rcases hs with hs | hs <;> exact absurd hs (by decide))
    (fun _ _ _ hs _ => absurd hs (by decide))

open Classical in
/-- The value of the lift on the class of a diagram. -/
theorem treeLift_of {M : Type*} [AddCommGroup M] [Module k M] (f : TangleDiagram (Fin m) → M)
    (hiso) (has) (hihx) (D : TangleDiagram (Fin m)) :
    treeLift k m j f hiso has hihx (of k _ D) =
      if D.IsTree ∧ Fintype.card D.V = j then f D else 0 := by
  unfold treeLift
  rw [lift_of]

/-- **The universal property of `T_j(m)`.**  A function on the trees with `j` trivalent vertices
that takes equal values on identified trees and respects AS and IHX gives exactly one linear map
on `T_j(m)`. -/
theorem existsUnique_linearMap_treeSpace {M : Type*} [AddCommGroup M] [Module k M]
    (f : TangleDiagram (Fin m) → M)
    (hiso : ∀ D E, D.IsTree → Fintype.card D.V = j →
      TangleDiagram.Iso (fun _ : Fin m => SiteKind.asterisk) D E → f E = f D)
    (has : ∀ (D : TangleDiagram (Fin m)) (v : D.V) (i l : Fin 3), i ≠ l → D.IsTree →
      Fintype.card D.V = j → f (D.swapSlots v i l) = - f D)
    (hihx : ∀ (D : TangleDiagram (Fin m)) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w → D.IsTree →
      Fintype.card D.V = j →
        f D = f (D.ihxSwap v w 1 hD (by decide)) + f (D.ihxSwap v w 2 hD (by decide))) :
    ∃! φ : treeSpace k m j →ₗ[k] M,
      ∀ (D : TangleDiagram (Fin m)) (hD : D.IsTree) (hj : Fintype.card D.V = j),
        φ ⟨of k _ D, of_mem_treeSpace hD hj⟩ = f D := by
  classical
  refine ⟨(treeLift k m j f hiso has hihx).comp (treeSpace k m j).subtype, fun D hD hj => ?_,
    fun ψ hψ => ?_⟩
  · exact (treeLift_of f hiso has hihx D).trans (if_pos ⟨hD, hj⟩)
  · refine LinearMap.ext fun ⟨x, hx⟩ => ?_
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, hD, hj, rfl⟩ := hy
      exact (hψ D hD hj).trans ((treeLift_of f hiso has hihx D).trans (if_pos ⟨hD, hj⟩)).symm
    | zero => exact (map_zero ψ).trans (map_zero _).symm
    | add a b _ _ ha hb =>
      exact (map_add ψ ⟨a, _⟩ ⟨b, _⟩).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ _ _).symm)
    | smul c a _ ha =>
      exact (map_smul ψ c ⟨a, _⟩).trans ((congrArg (c • ·) ha).trans (map_smul _ _ _).symm)

/-- The projection of `B(m)` onto the trees with `j` trivalent vertices. -/
def treeProj (k : Type*) [CommRing k] (m j : ℕ) :
    TangleSpace k (fun _ : Fin m => SiteKind.asterisk) →ₗ[k]
      TangleSpace k (fun _ : Fin m => SiteKind.asterisk) :=
  treeLift k m j (of k _) (fun _ _ _ _ h => of_iso h)
    (fun D v _ _ hil _ _ => of_swapSlots D v hil)
    (fun D _ _ hD hvw _ _ => of_ihx D hD hvw)

/-- The projection fixes `T_j`. -/
theorem treeProj_eq_self {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ treeSpace k m j) : treeProj k m j x = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, hj, rfl⟩ := hy
    exact (treeLift_of _ _ _ _ D).trans (if_pos ⟨hD, hj⟩)
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, ha]

/-- The projection kills every diagram that is not a tree with `j` trivalent vertices. -/
theorem treeProj_of_eq_zero {D : TangleDiagram (Fin m)}
    (hD : ¬ (D.IsTree ∧ Fintype.card D.V = j)) : treeProj k m j (of k _ D) = 0 :=
  by rw [treeProj, treeLift_of, if_neg hD]

/-- A non-zero class of a diagram that is not a tree with `j` trivalent vertices is not in
`T_j`. -/
theorem notMem_treeSpace {D : TangleDiagram (Fin m)}
    (hD : ¬ (D.IsTree ∧ Fintype.card D.V = j))
    (h0 : of k (fun _ : Fin m => SiteKind.asterisk) D ≠ 0) : of k _ D ∉ treeSpace k m j :=
  fun h => h0 ((treeProj_eq_self h).symm.trans (treeProj_of_eq_zero hD))

/-- `T_j` meets the span of the diagrams with a cycle in zero. -/
theorem disjoint_treeSpace_cyclePart :
    Disjoint (treeSpace k m j) (cyclePart k (fun _ : Fin m => SiteKind.asterisk)) := by
  have h : cyclePart k (fun _ : Fin m => SiteKind.asterisk) ≤
      LinearMap.ker (treeProj k m j) :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨D, hD, rfl⟩
      exact treeProj_of_eq_zero fun h => h.1.2 hD
  exact Submodule.disjoint_def.mpr fun x hx hc => (treeProj_eq_self hx).symm.trans (h hc)

/-- A tree with `j` trivalent vertices has degree `j + 1`, half its number of vertices. -/
theorem treeSpace_le_degreePart :
    treeSpace k m j ≤ degreePart k (fun _ : Fin m => SiteKind.asterisk) (j + 1) :=
  Submodule.span_le.mpr <| by
    rintro _ ⟨D, hD, hj, rfl⟩
    have h1 := hD.card_add_two_eq_card
    have h2 := hD.card_eq_degree_add_one
    exact Submodule.subset_span ⟨D, by omega, rfl⟩

/-- The map of trees to `H ⊗ L(H)` takes `T_j` into the kernel of the bracket on
`H ⊗ L_{j+1}(H)`. -/
theorem treeMap_mem_bracketKernel {x : TangleSpace k (fun _ : Fin m => SiteKind.asterisk)}
    (hx : x ∈ treeSpace k m j) :
    treeMap k m x ∈ FreeLieAlgebra.bracketKernelB k (Fin m) (j + 1) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨D, hD, hj, rfl⟩ := hy
    rw [treeMap_of_isTree k m hD]
    have h := treeTensor_mem_bracketKernel k hD
    rwa [← hD.card_add_two_eq_card, hj] at h
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- A strut lies in `T_0`. -/
theorem strandChord_mem_treeSpace_zero (a b : Fin m) :
    of k _ (strandChord a b) ∈ treeSpace k m 0 :=
  of_mem_treeSpace (strandChord_isTree a b) rfl

/-- A tripod lies in `T_1`. -/
theorem strandTripod_mem_treeSpace_one (a b c : Fin m) :
    of k _ (strandTripod a b c) ∈ treeSpace k m 1 :=
  of_mem_treeSpace (strandTripod_isTree a b c) rfl

/-- A strut lies in no `T_j` with `j ≠ 0`. -/
theorem strandChord_notMem_treeSpace [Nontrivial k] (a b : Fin m) (hj : j ≠ 0) :
    of k _ (strandChord a b) ∉ treeSpace k m j :=
  notMem_treeSpace (fun h => hj (h.2.symm.trans rfl))
    (of_ne_zero_of_card_eq_zero k _ _ rfl)

/-- Over a nontrivial ring `T_1(3)` is not zero, and the tripod on three colours lies in no other
`T_j`. -/
theorem strandTripod_three [Nontrivial k] :
    treeSpace k 3 1 ≠ ⊥ ∧ ∀ l : ℕ, l ≠ 1 →
      of k (fun _ : Fin 3 => SiteKind.asterisk) (strandTripod (0 : Fin 3) 1 2) ∉
        treeSpace k 3 l :=
  ⟨fun h => colouredOpenAlgebra.of_strandTripod_ne_zero k
      ((Submodule.eq_bot_iff _).mp h _ (strandTripod_mem_treeSpace_one 0 1 2)),
    fun _ hl => notMem_treeSpace (fun h => hl (h.2.symm.trans rfl))
      (colouredOpenAlgebra.of_strandTripod_ne_zero k)⟩

/-- Two struts side by side are not connected and lie in no `T_j`. -/
theorem twoStruts_notMem_treeSpace [Nontrivial k] (a b c d : Fin m) :
    of k (fun _ : Fin m => SiteKind.asterisk) ((strandChord a b).stack (strandChord c d)) ∉
      treeSpace k m j := by
  refine notMem_treeSpace (fun h => ?_) (of_ne_zero_of_card_eq_zero k _ _ rfl)
  have h1 := h.1.card_add_two_eq_card
  have hV : Fintype.card ((strandChord a b).stack (strandChord c d)).V = 0 := rfl
  have hL : Fintype.card ((strandChord a b).stack (strandChord c d)).L = 4 := rfl
  omega

/-- The rim of the wheel with two spokes is a cycle. -/
theorem twoWheel_hasCycle : (colouredWheel fun _ : Fin 2 => (0 : Fin 1)).graph.HasCycle := by
  refine ⟨Sum.inl ((0 : Fin 2), (1 : Fin 3)), ?_⟩
  refine (Relation.TransGen.single (b := Sum.inl ((1 : Fin 2), (1 : Fin 3))) ?_).tail ?_
  · refine ⟨rfl, ?_⟩
    change (Sum.inl ((1 : Fin 2), (1 : Fin 3)) : HalfEdge (Fin 2) (Fin 2)) ≠
      (wheelGraph 2).pair (Sum.inl ((0 : Fin 2), (1 : Fin 3)))
    decide
  · refine ⟨rfl, ?_⟩
    change (Sum.inl ((0 : Fin 2), (1 : Fin 3)) : HalfEdge (Fin 2) (Fin 2)) ≠
      (wheelGraph 2).pair (Sum.inl ((1 : Fin 2), (1 : Fin 3)))
    decide

/-- The wheel with two spokes is not zero in `B(1)`. -/
theorem of_twoWheel_ne_zero :
    of ℚ (fun _ : Fin 1 => SiteKind.asterisk)
      (colouredWheel fun _ : Fin 2 => (0 : Fin 1)) ≠ 0 := by
  intro h
  have h1 := so3Lift_of ℚ (fun _ : Fin 1 => SiteKind.asterisk)
    (fun _ l => (l.map (![1, 0, 0] : Fin 3 → ℚ)).prod) (fun _ h => by cases h)
    (fun _ _ _ h => (List.Perm.map _ h).prod_eq)
    (fun _ h => by rcases h with h | h <;> cases h)
    (colouredWheel fun _ : Fin 2 => (0 : Fin 1))
  rw [h, map_zero] at h1
  have e : (colouredWheel fun _ : Fin 2 => (0 : Fin 1)).so3Sum (fun _ l => (l.map (![1, 0, 0] : Fin 3 → ℚ)).prod) =
      (wheelDiagram 2).so3Sum (fun _ l => (l.map (![1, 0, 0] : Fin 3 → ℚ)).prod) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.prod_unique, Fintype.prod_unique]
    rfl
  rw [e, ← so3Open_of, so3Open_wheelDiagram_two] at h1
  norm_num [Matrix.cons_val_two] at h1

/-- The wheel with two spokes is connected, not zero, and lies in no `T_j`: connectedness alone
does not make a diagram a tree. -/
theorem twoWheel_notMem_treeSpace :
    of ℚ (fun _ : Fin 1 => SiteKind.asterisk)
      (colouredWheel fun _ : Fin 2 => (0 : Fin 1)) ∉ treeSpace ℚ 1 j :=
  notMem_treeSpace (fun h => h.1.2 twoWheel_hasCycle) of_twoWheel_ne_zero

end TreeSpaceSanity

end Jacobi

end
