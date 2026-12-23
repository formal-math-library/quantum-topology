/-
The system of lines of a grid with crossing boxes.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.BoxData
import Canon.Lemmas.FloerApplications.KhovanovRank.LineSystemMap
import Canon.Lemmas.FloerApplications.KhovanovRank.MarkedLine

/-!
# Grids with crossing boxes

A `FarFloer.KhovanovRank.BoxGrid` has boxes, each made of two adjacent columns with four marks of
weights `a`, `b`, `A`, `a + b + A`, and weighted cells in the other columns.  Every line carries
three slots, which are switched only at the middle lines of the boxes, by the matrices of
`FarFloer.KhovanovRank.boxUp` with the parameter `u b`.  This gives a system of lines, so its count
squares to the scalar `FarFloer.KhovanovRank.BoxGrid.potential`; off the lines where the parameter
is not zero the count never lowers a slot.

## Main declarations

* `FarFloer.KhovanovRank.BoxGrid`, `FarFloer.KhovanovRank.BoxGrid.system`.
* `FarFloer.KhovanovRank.BoxGrid.system_totalScalar`: the potential.
* `FarFloer.KhovanovRank.BoxGrid.totalMatrix_apply_eq_zero_of_lt`: triangularity.
-/

open Finset Matrix Grid

namespace FarFloer.KhovanovRank

/-- A grid with crossing boxes: the middle lines of the boxes, their marks and weights, the
parameter `T`, and the weights of the cells of the other columns. -/
structure BoxGrid (n : ℕ) (R : Type*) [CommRing R] (ι : Type*) where
  /-- The middle line of a box. -/
  mid : ι → Fin n
  mid_injective : Function.Injective mid
  mid_separated : ∀ i j, finRotate n (mid i) ≠ mid j
  /-- The rows of the four marks of a box. -/
  marks : ι → FourMarks n
  /-- The weights of the first three marks of a box. -/
  wt : ι → Fin 3 → R
  /-- The deformation parameter. -/
  deform : R
  /-- The weights of the cells of the columns outside the boxes. -/
  cell : Fin n → Fin n → R

namespace BoxGrid

variable {n : ℕ} {R : Type*} [CommRing R] {ι : Type*} (G : BoxGrid n R ι)

/-- The weights of the steps of a line that is not the middle of a box: the cells to its right,
or one in the left column of a box. -/
noncomputable def plainWeight (c j : Fin n) : R := by
  classical exact if ∃ i, G.mid i = finRotate n c then 1 else G.cell c j

/-- A line of scalars that moves only upwards. -/
noncomputable def plainLine (c : Fin n) : LineTransport n R (Matrix (Fin 3) (Fin 3) R) where
  up j := G.plainWeight c j • 1
  down _ := 1
  weight := G.plainWeight c
  up_mul_down j := by rw [mul_one]
  down_mul_up j := by rw [one_mul]

variable [CharP R 2]

/-- The middle line of a box. -/
noncomputable def boxLine (u : ι → R) (i : ι) : LineTransport n R (Matrix (Fin 3) (Fin 3) R) :=
  (G.marks i).transport (boxUp (G.wt i 0) (G.wt i 1) (G.wt i 2) (u i))
    (boxDown (G.wt i 0) (G.wt i 1) (G.wt i 2) (u i))
    (boxWeight (G.wt i 0) (G.wt i 1) (G.wt i 2))
    (fun k => (boxUp_mul_boxDown _ _ _ _ k).1) (fun k => (boxUp_mul_boxDown _ _ _ _ k).2)

/-- The transport of a line. -/
noncomputable def line (u : ι → R) (c : Fin n) : LineTransport n R (Matrix (Fin 3) (Fin 3) R) := by
  classical exact if h : ∃ i, G.mid i = c then G.boxLine u h.choose else G.plainLine c

/-- The carried family of a line. -/
noncomputable def conn (u : ι → R) (c : Fin n) : Fin n → Matrix (Fin 3) (Fin 3) R := by
  classical
  exact if h : ∃ i, G.mid i = c then
      (G.marks h.choose).carried
        (boxConn (G.wt h.choose 0) (G.wt h.choose 1) (G.wt h.choose 2) G.deform (u h.choose))
    else 0

/-- The scalar of a line. -/
noncomputable def lineScalar (u : ι → R) (c : Fin n) : R := by
  classical
  exact if h : ∃ i, G.mid i = c then
      boxScalar (G.wt h.choose 0) (G.wt h.choose 1) (G.wt h.choose 2) G.deform (u h.choose)
    else ∏ j, G.plainWeight c j

/-- The transport at a box. -/
theorem line_mid (u : ι → R) (i : ι) : G.line u (G.mid i) = G.boxLine u i := by
  have h : ∃ j, G.mid j = G.mid i := ⟨i, rfl⟩
  rw [line, dif_pos h, G.mid_injective h.choose_spec]

/-- The transport elsewhere. -/
theorem line_of_ne (u : ι → R) {c : Fin n} (h : ∀ i, G.mid i ≠ c) :
    G.line u c = G.plainLine c := by
  rw [line, dif_neg fun ⟨i, hi⟩ => h i hi]

omit [CharP R 2] in
/-- The carried family at a box. -/
theorem conn_mid (u : ι → R) (i : ι) : G.conn u (G.mid i) =
    (G.marks i).carried (boxConn (G.wt i 0) (G.wt i 1) (G.wt i 2) G.deform (u i)) := by
  have h : ∃ j, G.mid j = G.mid i := ⟨i, rfl⟩
  rw [conn, dif_pos h, G.mid_injective h.choose_spec]

omit [CharP R 2] in
/-- The carried family elsewhere. -/
theorem conn_of_ne (u : ι → R) {c : Fin n} (h : ∀ i, G.mid i ≠ c) : G.conn u c = 0 := by
  rw [conn, dif_neg fun ⟨i, hi⟩ => h i hi]

omit [CharP R 2] in
/-- The scalar at a box. -/
theorem lineScalar_mid (u : ι → R) (i : ι) : G.lineScalar u (G.mid i) =
    boxScalar (G.wt i 0) (G.wt i 1) (G.wt i 2) G.deform (u i) := by
  have h : ∃ j, G.mid j = G.mid i := ⟨i, rfl⟩
  rw [lineScalar, dif_pos h, G.mid_injective h.choose_spec]

/-- **The system of lines** of a grid with boxes. -/
noncomputable def system (u : ι → R) : LineSystem n R fun _ : Fin n => Fin 3 where
  line := G.line u
  conn := G.conn u
  scalar := G.lineScalar u
  conn_up c j := by
    by_cases h : ∃ i, G.mid i = c
    · obtain ⟨i, rfl⟩ := h
      rw [conn_mid, line_mid]
      exact (G.marks i).carried_up _ _ (fun k => boxConn_mul_boxUp _ _ _ _ _ k) j
    · rw [conn_of_ne G u fun i hi => h ⟨i, hi⟩]
      simp
  conn_down c j := by
    by_cases h : ∃ i, G.mid i = c
    · obtain ⟨i, rfl⟩ := h
      rw [conn_mid, line_mid]
      exact (G.marks i).carried_down _ _ (fun k => boxConn_mul_boxDown _ _ _ _ _ k) j
    · rw [conn_of_ne G u fun i hi => h ⟨i, hi⟩]
      simp
  one_side c := by
    by_cases h : ∃ i, G.mid i = finRotate n c
    · refine Or.inl fun j => ?_
      have hc : ∀ i, G.mid i ≠ c := fun i hi => by
        obtain ⟨i', hi'⟩ := h
        exact G.mid_separated i i' (by rw [hi, hi'])
      rw [line_of_ne G u hc]
      change G.plainWeight c j • (1 : Matrix (Fin 3) (Fin 3) R) = 1
      rw [plainWeight, if_pos h, one_smul]
    · refine Or.inr fun j => ?_
      rw [line_of_ne G u fun i hi => h ⟨i, hi⟩]
      rfl
  conn_sq c p := by
    by_cases h : ∃ i, G.mid i = c
    · obtain ⟨i, rfl⟩ := h
      obtain ⟨hU, hD⟩ := (G.marks i).path_full_up (boxUp (G.wt i 0) (G.wt i 1) (G.wt i 2) (u i))
        (boxDown (G.wt i 0) (G.wt i 1) (G.wt i 2) (u i))
        (boxWeight (G.wt i 0) (G.wt i 1) (G.wt i 2))
        (fun k => (boxUp_mul_boxDown _ _ _ _ k).1) (fun k => (boxUp_mul_boxDown _ _ _ _ k).2) p
      rw [conn_mid, line_mid, lineScalar_mid, boxLine, hU, hD]
      exact boxConn_sq _ _ _ _ _ _
    · have hc : ∀ i, G.mid i ≠ c := fun i hi => h ⟨i, hi⟩
      obtain ⟨hU, hD⟩ := (G.plainLine c).path_full_scalar p (fun _ => rfl) fun _ => rfl
      rw [conn_of_ne G u hc, line_of_ne G u hc, hU, hD, lineScalar, dif_neg h]
      have h2 : (1 : Matrix (Fin 3) (Fin 3) R) + 1 = 0 :=
        Matrix.ext fun _ _ => CharTwo.add_self_eq_zero _
      rw [Pi.zero_apply, mul_zero, zero_add, add_assoc, h2, add_zero]
      rfl

/-- The product of the weights of a row. -/
noncomputable def rowProduct (j : Fin n) : R :=
  ∏ c, (G.line (0 : ι → R) c).weight j

/-- The weights of the steps do not depend on the parameters. -/
theorem weight_line (u : ι → R) (c j : Fin n) :
    (G.line u c).weight j = (G.line (0 : ι → R) c).weight j := by
  by_cases h : ∃ i, G.mid i = c
  · obtain ⟨i, rfl⟩ := h
    rw [line_mid, line_mid]
    rfl
  · rw [line_of_ne G u fun i hi => h ⟨i, hi⟩, line_of_ne G _ fun i hi => h ⟨i, hi⟩]

/-- The potential of the grid: the scalar of the count without parameters. -/
noncomputable def potential : R :=
  ∑ c, G.lineScalar (0 : ι → R) c + ∑ j, G.rowProduct j

variable [Fintype ι]

/-- **The square of the count**: the potential plus the parameters. -/
theorem system_totalScalar (u : ι → R) :
    (G.system u).totalScalar = G.potential + ∑ i, u i := by
  classical
  have h : ∀ c, G.lineScalar u c =
      G.lineScalar (0 : ι → R) c + ∑ i, if G.mid i = c then u i else 0 := by
    intro c
    by_cases hc : ∃ i, G.mid i = c
    · obtain ⟨i, rfl⟩ := hc
      rw [lineScalar_mid, lineScalar_mid, Fintype.sum_eq_single i fun j hj => if_neg fun e =>
        hj (G.mid_injective e), if_pos rfl, boxScalar, boxScalar, Pi.zero_apply]
      ring
    · rw [lineScalar, lineScalar, dif_neg hc, dif_neg hc,
        sum_eq_zero (fun i _ => if_neg fun e => hc ⟨i, e⟩), add_zero]
  simp only [LineSystem.totalScalar, system, potential, rowProduct, weight_line, h,
    sum_add_distrib]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true]
  ring

omit [Fintype ι] in
/-- **Triangularity**: off the parameters that are not zero, the count never lowers a slot. -/
theorem totalMatrix_apply_eq_zero_of_lt (u : ι → R) {c : Fin n}
    (hc : ∀ i, G.mid i = c → u i = 0) {x y : Equiv.Perm (Fin n)} {s t : Fin n → Fin 3}
    (h : t c < s c) : (G.system u).totalMatrix (x, s) (y, t) = 0 := by
  have hbox : ∀ (a b A T : R) (k : Fin 4),
      boxUp a b A (0 : R) k ∈ LineSystem.upperMonoid (fun i : Fin 3 => i.val) ∧
      boxDown a b A (0 : R) k ∈ LineSystem.upperMonoid (fun i : Fin 3 => i.val) ∧
      boxConn a b A T (0 : R) k ∈ LineSystem.upperMonoid (fun i : Fin 3 => i.val) := by
    intro a b A T k
    refine ⟨fun i j hij => ?_, fun i j hij => ?_, fun i j hij => ?_⟩ <;> fin_cases k <;>
      fin_cases i <;> fin_cases j <;> simp_all [boxUp, boxDown, boxConn]
  have hone : (1 : Matrix (Fin 3) (Fin 3) R) ∈ LineSystem.upperMonoid (fun i : Fin 3 => i.val) :=
    one_mem _
  refine (G.system u).totalMatrix_apply_eq_zero c (fun i : Fin 3 => i.val) (fun j => ?_)
    (fun j => ?_) (fun j => ?_) h
  all_goals
    by_cases hm : ∃ i, G.mid i = c
    · obtain ⟨i, rfl⟩ := hm
      simp only [system, line_mid, conn_mid, boxLine, FourMarks.transport, FourMarks.carried,
        hc i rfl]
      first
        | exact (hbox _ _ _ _ _).2.2
        | (split_ifs; exacts [(hbox _ _ _ G.deform _).1, hone])
        | (split_ifs; exacts [(hbox _ _ _ G.deform _).2.1, hone])
    · simp only [system, line_of_ne G u fun i hi => hm ⟨i, hi⟩,
        conn_of_ne G u fun i hi => hm ⟨i, hi⟩, plainLine]
      first
        | exact hone
        | exact fun a b _ => rfl
        | exact fun a b hab => by
            rw [Matrix.smul_apply, Matrix.one_apply_ne fun e => by rw [e] at hab; omega, smul_zero]

end BoxGrid

end FarFloer.KhovanovRank
