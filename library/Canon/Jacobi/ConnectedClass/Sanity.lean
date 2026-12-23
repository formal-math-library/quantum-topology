/-
Tests for the projection onto the connected part.
-/
import Canon.Jacobi.ConnectedClass
import Canon.Jacobi.Connected
import Canon.Jacobi.Truncation
import Canon.Lemmas.Jacobi.Connected
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.Sum
import Canon.Lemmas.FurtherNotions.DisconnectedGraph

/-!
# Tests for `Canon.Jacobi.ConnectedClass`

* the theta graph is fixed, and its class is not zero;
* the empty graph and the union of two theta graphs, whose classes are not zero, are killed;
* the map is the identity on the connected part, keeps the degree and kills every product of two
  graphs that are not empty; over every commutative ring it is the one linear map with these values
  that also kills the unit;
* its values on the classes of graphs are these, and do not depend on the names of the vertices.
-/

noncomputable section

namespace Jacobi.ConnectedClassSanity

open Diagram

/-- Two disjoint theta graphs on four vertices. -/
def twoThetas : Diagram (Fin 4) Empty :=
  ((theta.sum theta).relabel finSumFinEquiv).relabelLegs (Equiv.sumEmpty Empty Empty)

theorem not_connected_twoThetas : ¬ twoThetas.Connected := by
  intro h
  have h' := h.relabelLegs (Equiv.sumEmpty Empty Empty).symm
  have he : twoThetas.relabelLegs (Equiv.sumEmpty Empty Empty).symm =
      (theta.sum theta).relabel finSumFinEquiv :=
    Diagram.ext fun x => by
      rcases x with ⟨v, i⟩ | e
      · simp [twoThetas]
        rcases ((theta.sum theta).relabel finSumFinEquiv).pair (Sum.inl (v, i)) with a | a
        · rfl
        · exact a.elim Empty.elim Empty.elim
      · exact e.elim Empty.elim Empty.elim
  rw [he, connected_relabel_iff] at h'
  obtain ⟨-, hl⟩ := h'
  have hside : ∀ a b : (Fin 2 ⊕ Fin 2) ⊕ (Empty ⊕ Empty), (theta.sum theta).Linked a b →
      ((∃ v, a = Sum.inl (Sum.inl v)) → ∃ v, b = Sum.inl (Sum.inl v)) := by
    intro a b hab
    induction hab with
    | refl => exact id
    | tail _ hbc ih =>
      intro ha
      obtain ⟨v, rfl⟩ := ih ha
      obtain ⟨x, hx, hy⟩ := hbc
      rcases x with ⟨w | w, i⟩ | e
      · rw [show (theta.sum theta).pair (Sum.inl (Sum.inl w, i)) = _ from
          sum_pair_inl theta theta (Sum.inl (w, i))] at hy
        revert hy
        rcases theta.pair (Sum.inl (w, i)) with ⟨w', i'⟩ | e <;> intro hy
        · exact ⟨w', hy.symm.trans rfl⟩
        · exact e.elim
      · exact absurd hx (fun h => Sum.inr_ne_inl (Sum.inl_injective h))
      · exact e.elim Empty.elim Empty.elim
  obtain ⟨v, hv⟩ := hside _ _ (hl (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 0))) ⟨0, rfl⟩
  simp at hv

theorem of_twoThetas_ne_zero : Space.of ℚ 4 twoThetas ≠ 0 := by
  intro h
  apply cls_theta_sum_theta_ne_zero ℚ
  rw [← cls_relabel _ finSumFinEquiv]
  have h1 := congrArg (Space.relabelLegs ℚ (Equiv.sumEmpty Empty Empty).symm) h
  rw [map_zero, Space.relabelLegs_of] at h1
  rw [cls_fin, ← h1]
  congr 1
  exact Diagram.ext fun x => by
    rcases x with ⟨v, i⟩ | e
    · simp [twoThetas]
      rcases ((theta.sum theta).relabel finSumFinEquiv).pair (Sum.inl (v, i)) with a | a
      · rfl
      · exact a.elim Empty.elim Empty.elim
    · exact e.elim Empty.elim Empty.elim

/-- Value: the theta graph is fixed, and its class is not zero. -/
theorem connectedProjection_theta :
    (connectedProjection ℚ (Space.of ℚ 2 theta) : Space ℚ Empty) = Space.of ℚ 2 theta ∧
      Space.of ℚ 2 theta ≠ 0 :=
  ⟨connectedProjection_of_connected ℚ theta_connected,
    by rw [← cls_fin]; exact cls_theta_ne_zero ℚ⟩

/-- Value: the unit of the algebra of graphs, the empty graph, is killed, though it is not
zero. -/
theorem connectedProjection_one :
    connectedProjection ℚ (1 : Space ℚ Empty) = 0 ∧ (1 : Space ℚ Empty) ≠ 0 := by
  constructor
  · rw [Space.one_def, cls_fin]
    refine connectedProjection_of_not_connected ℚ fun h => ?_
    obtain ⟨v | e⟩ := h.1
    exacts [v.elim0, e.elim]
  · intro h
    let count : Space ℚ Empty →ₗ[ℚ] ℚ :=
      Space.lift (fun n _ => if n = 0 then 1 else 0) (fun _ _ _ => rfl)
        (fun n _ v _ _ _ => by simp [show n ≠ 0 from fun h => (h ▸ v).elim0])
        (fun n _ v _ _ _ => by simp [show n ≠ 0 from fun h => (h ▸ v).elim0])
    rw [Space.one_def, cls_fin] at h
    simpa [count] using congrArg count h

/-- Value: the union of two theta graphs is killed, though its class is not zero. -/
theorem connectedProjection_twoThetas :
    connectedProjection ℚ (Space.of ℚ 4 twoThetas) = 0 ∧ Space.of ℚ 4 twoThetas ≠ 0 :=
  ⟨connectedProjection_of_not_connected ℚ not_connected_twoThetas, of_twoThetas_ne_zero⟩

/-- Property: the map is the identity on the connected part, so it is a projection onto it. -/
theorem connectedProjection_apply_coe (x : connSubmodule ℚ Empty) :
    connectedProjection ℚ (x : Space ℚ Empty) = x := by
  suffices h : ∀ y ∈ connSubmodule ℚ Empty,
      (connectedProjection ℚ y : Space ℚ Empty) = y from Subtype.ext (h x x.2)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, D, hD, rfl⟩ := hz
    exact connectedProjection_of_connected ℚ hD
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

/-- Property: the degree is kept, so the map restricts to `A_d → A_d` for each `d`. -/
theorem connectedProjection_mem_degreePart {d : ℕ} {y : Space ℚ Empty}
    (hy : y ∈ Space.degreePart ℚ d) :
    (connectedProjection ℚ y : Space ℚ Empty) ∈ Space.degreePart ℚ d := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, rfl⟩ := hz
    by_cases hD : D.Connected
    · rw [connectedProjection_of_connected ℚ hD]
      exact Space.of_mem_trivalentPart ℚ _ D
    · rw [connectedProjection_of_not_connected ℚ hD]
      exact zero_mem _
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, Submodule.coe_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul, Submodule.coe_smul]; exact Submodule.smul_mem _ r ha

/-- Value: on a graph the class `π_c(D)` is the class of `D` for the theta graph, and zero for the
union of two theta graphs. -/
theorem connectedClass_theta_twoThetas :
    connectedClass ℚ theta = Space.of ℚ 2 theta ∧ connectedClass ℚ theta ≠ 0 ∧
      connectedClass ℚ twoThetas = 0 :=
  ⟨connectedClass_of_connected ℚ theta_connected,
    by rw [connectedClass_of_connected ℚ theta_connected, ← cls_fin]; exact cls_theta_ne_zero ℚ,
    connectedClass_of_not_connected ℚ not_connected_twoThetas⟩

/-- Value: the theta graph keeps its class, which is not zero. -/
theorem connectedClass_theta :
    connectedClass ℚ theta = Space.of ℚ 2 theta ∧ connectedClass ℚ theta ≠ 0 :=
  ⟨connectedClass_theta_twoThetas.1, connectedClass_theta_twoThetas.2.1⟩

/-- Property: over every commutative ring each connected graph, of any degree, keeps its class
under `π_c`. -/
theorem connectedClass_connected (R : Type*) [CommRing R] {n : ℕ} {D : Diagram (Fin n) Empty}
    (h : D.Connected) : connectedClass R D = Space.of R n D :=
  connectedClass_of_connected R h

/-- Value: the necklace graph, a connected graph of degree two, keeps its class, which is not
zero. -/
theorem connectedClass_necklace :
    connectedClass ℚ necklace = Space.of ℚ 4 necklace ∧ connectedClass ℚ necklace ≠ 0 := by
  have h01 : necklace.Linked (Sum.inl 0) (Sum.inl 1) := .single ⟨Sum.inl (0, 1), rfl, rfl⟩
  have h12 : necklace.Linked (Sum.inl 1) (Sum.inl 2) := .single ⟨Sum.inl (1, 0), rfl, rfl⟩
  have h03 : necklace.Linked (Sum.inl 0) (Sum.inl 3) := .single ⟨Sum.inl (0, 0), rfl, rfl⟩
  have hall : ∀ a : Fin 4 ⊕ Empty, necklace.Linked (Sum.inl 0) a := by
    rintro (v | e)
    · fin_cases v
      exacts [Linked.refl _ _, h01, h01.trans h12, h03]
    · exact e.elim
  rw [connectedClass_connected ℚ ⟨⟨Sum.inl 0⟩, fun a b => (hall a).symm.trans (hall b)⟩]
  exact ⟨rfl, by rw [← cls_fin]; exact cls_necklace_ne_zero ℚ⟩

/-- Value: the empty graph has the class zero under `π_c`. -/
theorem connectedClass_nil : connectedClass ℚ (Diagram.nil (Fin 0) Empty) = 0 :=
  connectedClass_of_not_connected ℚ fun h => by
    obtain ⟨v | e⟩ := h.1
    exacts [v.elim0, e.elim]

/-- Property: the names of the vertices do not matter. -/
theorem connectedClass_relabel {n : ℕ} (D : Diagram (Fin n) Empty) (f : Equiv.Perm (Fin n)) :
    connectedClass ℚ (D.relabel f) = connectedClass ℚ D := by
  rw [connectedClass, connectedClass, Space.of_relabel]

/-- In a disjoint union no chain of edges leads from the first graph to the second. -/
theorem isLeft_eq_of_linked {n m : ℕ} (D : Diagram (Fin n) Empty) (E : Diagram (Fin m) Empty)
    {a b : (Fin n ⊕ Fin m) ⊕ (Empty ⊕ Empty)} (h : (D.sum E).Linked a b) :
    Sum.elim Sum.isLeft Sum.isLeft a = Sum.elim Sum.isLeft Sum.isLeft b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    rw [ih]
    obtain ⟨x, rfl, rfl⟩ := hbc
    obtain ⟨y, rfl⟩ := (sumEquiv (Fin n) (Fin m) Empty Empty).surjective x
    rcases y with y | y
    · rw [sum_pair_inl, vertexOf_sumEquiv_inl, vertexOf_sumEquiv_inl]
      rcases vertexOf y with v | l <;> rcases vertexOf (D.pair y) with v' | l' <;> rfl
    · rw [sum_pair_inr, vertexOf_sumEquiv_inr, vertexOf_sumEquiv_inr]
      rcases vertexOf y with v | l <;> rcases vertexOf (E.pair y) with v' | l' <;> rfl

/-- The disjoint union of two graphs that are not empty is not connected. -/
theorem not_connected_closedSum {n m : ℕ} (D : Diagram (Fin (n + 1)) Empty)
    (E : Diagram (Fin (m + 1)) Empty) :
    ¬ ((D.closedSum E).relabel finSumFinEquiv).Connected := by
  intro h
  rw [connected_relabel_iff] at h
  have h' := h.relabelLegs (Equiv.sumEmpty Empty Empty).symm
  have he : (D.closedSum E).relabelLegs (Equiv.sumEmpty Empty Empty).symm = D.sum E := by
    rw [closedSum, relabelLegs, relabelLegs, map_map]
    refine (congrArg (fun e => Diagram.map e _) ?_).trans (map_refl _)
    ext x
    rcases x with ⟨v, i⟩ | l
    · rfl
    · exact l.elim Empty.elim Empty.elim
  rw [he] at h'
  have := isLeft_eq_of_linked D E (h'.2 (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr 0)))
  simp at this

/-- Property: the disjoint union of two graphs that are not empty has the class zero under
`π_c`. -/
theorem connectedClass_closedSum {n m : ℕ} (D : Diagram (Fin (n + 1)) Empty)
    (E : Diagram (Fin (m + 1)) Empty) :
    connectedClass ℚ ((D.closedSum E).relabel finSumFinEquiv) = 0 :=
  connectedClass_of_not_connected ℚ (not_connected_closedSum D E)

/-- Property: the map kills the product of the classes of two graphs that are not empty. With the
values on the unit and on the connected part this determines it. -/
theorem connectedProjection_mul {n m : ℕ} (D : Diagram (Fin (n + 1)) Empty)
    (E : Diagram (Fin (m + 1)) Empty) :
    connectedProjection ℚ (Space.of ℚ (n + 1) D * Space.of ℚ (m + 1) E) = 0 := by
  refine Subtype.ext ?_
  have h := connectedClass_closedSum D E
  rwa [connectedClass, ← cls_fin, cls_relabel, ← Space.cls_mul_cls, cls_fin, cls_fin] at h

/-- Over every commutative ring the map is the one linear map that is the identity on the connected
part and sends to zero the unit and the products of two graphs that are not empty. -/
theorem eq_connectedProjection_iff (R : Type*) [CommRing R]
    (f : Space R Empty →ₗ[R] connSubmodule R Empty) :
    f = connectedProjection R ↔ (∀ x : connSubmodule R Empty, f x = x) ∧ f 1 = 0 ∧
      ∀ (n m : ℕ) (D : Diagram (Fin (n + 1)) Empty) (E : Diagram (Fin (m + 1)) Empty),
        f (Space.of R (n + 1) D * Space.of R (m + 1) E) = 0 := by
  have hnil : ∀ D : Diagram (Fin 0) Empty, ¬ D.Connected := by
    rintro D ⟨⟨v | l⟩, -⟩ <;> [exact v.elim0; exact l.elim]
  constructor
  · rintro rfl
    refine ⟨fun x => ?_, ?_, fun n m D E => ?_⟩
    · refine Subtype.ext ?_
      obtain ⟨x, hx⟩ := x
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨n, D, hD, rfl⟩ := hz
        exact connectedProjection_of_connected R hD
      | zero => simp
      | add a b _ _ ha hb => simp_all
      | smul r a _ ha => simp_all
    · rw [Space.one_def, cls_fin]
      exact connectedProjection_of_not_connected R (hnil _)
    · rw [← cls_fin, ← cls_fin, Space.cls_mul_cls, ← cls_relabel _ finSumFinEquiv, cls_fin]
      exact connectedProjection_of_not_connected R (not_connected_closedSum D E)
  · rintro ⟨hid, hone, hmul⟩
    refine LinearMap.ext fun x => ?_
    induction x using Space.induction_on with
    | h0 => simp
    | hadd a b ha hb => rw [map_add, map_add, ha, hb]
    | hsmul r a ha => rw [map_smul, map_smul, ha]
    | hof n D =>
      by_cases hD : D.Connected
      · exact (hid ⟨_, Submodule.subset_span ⟨n, D, hD, rfl⟩⟩).trans
          (Subtype.ext (connectedProjection_of_connected R hD).symm)
      · rw [connectedProjection_of_not_connected R hD]
        rcases n with _ | n
        · rwa [Space.one_def, cls_fin, show Diagram.nil (Fin 0) Empty = D from
            Diagram.ext fun x => by rcases x with ⟨v, -⟩ | l <;> [exact v.elim0; exact l.elim]]
            at hone
        · obtain ⟨a, b, E, F, h⟩ := FurtherNotions.exists_of_eq_mul R D hD
          rw [h, hmul]

end Jacobi.ConnectedClassSanity

end
