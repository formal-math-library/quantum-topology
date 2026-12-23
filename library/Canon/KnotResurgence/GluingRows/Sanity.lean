/-
Tests of the rows of the Neumann–Zagier matrices.
-/
import Canon.KnotResurgence.GluingRows
import Canon.KnotResurgence.CuspLoop.Sanity
import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Canon.Lemmas.TuraevViro.GluingExamples

/-!
# Tests: Neumann–Zagier rows and matrices of triangulations

* Every pair of opposite edges of a tetrahedron is counted twice among the edges, so the omitted
  edge loses nothing: the rows hold at some shapes exactly when all gluing equations and that of
  the loop do, and for integers exactly when they form a combinatorial flattening along the loop.
* The figure-eight triangulation with its meridian gives, in the quad types of
  Dimofte–Garoufalidis, their matrices, and in the standard ones the corresponding matrices.
* Matrices of a triangulation and a peripheral curve have `A Bᵀ` symmetric and independent rows;
  an edge with the circle around its end, and two components, give none.
-/

noncomputable section

open Finset

namespace TuraevViro.GluingRowsSanity

open GluedTetrahedra IdealExamples FigureEightCusp UpperHalfSpace

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- Each pair of opposite edges of each tetrahedron is met twice along all the edges. -/
theorem sum_edgeCount (t : T.Tet) (j : Fin 3) : ∑ e, T.edgeCount e t j = 2 := by
  classical
  have h2 : ∀ k : Fin 3, #{s : TetEdge | s.parameterIndex = k} = 2 := by decide
  rw [← h2 j, card_eq_sum_card_fiberwise (f := T.edge t) (t := univ) (by simp)]
  refine sum_congr rfl fun e _ => congrArg card ?_
  ext s
  simp [and_comm]

variable {ι : Type*} [Fintype ι] {tet : ι ≃ T.Tet} {L : T.CuspLoop} {A B : Matrix ι ι ℤ}
  {ν : ι → ℤ}

/-- A row read off from incidence numbers `G` with right-hand side `c`: for three integers of sum
`1` in each tetrahedron it says that their weighted sum is `c`. -/
theorem row_additive (i : ι) (G : T.Tet → Fin 3 → ℤ) (c : ℤ) (f f'' : ι → ℤ)
    (hG : ∀ j, A i j = G (tet j) 0 - G (tet j) 1 ∧ B i j = G (tet j) 2 - G (tet j) 1)
    (hν : ν i = c - ∑ t, G t 1) :
    (A.mulVec f + B.mulVec f'') i = ν i ↔
      ∑ t, ∑ k, G t k * ![f (tet.symm t), 1 - f (tet.symm t) - f'' (tet.symm t),
        f'' (tet.symm t)] k = c := by
  have h : ∑ t, ∑ k, G t k * ![f (tet.symm t), 1 - f (tet.symm t) - f'' (tet.symm t),
      f'' (tet.symm t)] k = (A.mulVec f + B.mulVec f'') i + ∑ t, G t 1 := by
    rw [← tet.sum_comp, ← tet.sum_comp (fun t => G t 1)]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← sum_add_distrib,
      Equiv.symm_apply_apply, (hG _).1, (hG _).2, Fin.sum_univ_three]
    exact sum_congr rfl fun j _ => by simp; ring
  rw [h, hν]
  constructor <;> intro e <;> linarith

/-- A row read off from incidence numbers `G` with right-hand side `c` says at shapes that the
weighted product of their parameters is `(-1)ᶜ`. -/
theorem row_multiplicative (i : ι) (G : T.Tet → Fin 3 → ℤ) (c : ℤ) (z : ι → ℂ)
    (hz : ∀ j, z j ≠ 0 ∧ z j ≠ 1)
    (hG : ∀ j, A i j = G (tet j) 0 - G (tet j) 1 ∧ B i j = G (tet j) 2 - G (tet j) 1)
    (hν : ν i = c - ∑ t, G t 1) :
    (∏ j, z j ^ A i j * (1 - 1 / z j) ^ B i j) = (-1 : ℂ) ^ ν i ↔
      ∏ t, ∏ k, edgeParameters (z (tet.symm t)) k ^ G t k = (-1 : ℂ) ^ c := by
  have hp : ∀ j k, edgeParameters (z j) k ≠ 0 := by
    intro j k
    obtain ⟨h0, h1⟩ := hz j
    fin_cases k <;> simp [edgeParameters, h0, sub_eq_zero, h1.symm, eq_comm (a := (1 : ℂ))]
    exact fun h => h1 (by simpa using congrArg (·⁻¹) h)
  have hmid : ∀ j, z j * edgeParameters (z j) 1 * (1 - 1 / z j) = -1 := fun j => by
    obtain ⟨h0, h1⟩ := hz j
    have : (1 : ℂ) - z j ≠ 0 := sub_ne_zero.2 h1.symm
    simp [edgeParameters]
    field_simp
    ring
  have hneg : (-1 : ℂ) ≠ 0 := by norm_num
  have hsum : ∏ j, (-1 : ℂ) ^ G (tet j) 1 = (-1) ^ ∑ t, G t 1 := by
    rw [← tet.sum_comp (fun t => G t 1)]
    induction (univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons j u hj ih => rw [prod_cons, sum_cons, ih, zpow_add₀ hneg]
  have h : ∏ t, ∏ k, edgeParameters (z (tet.symm t)) k ^ G t k =
      (∏ j, z j ^ A i j * (1 - 1 / z j) ^ B i j) * (-1) ^ ∑ t, G t 1 := by
    rw [← hsum, ← prod_mul_distrib, ← tet.prod_comp (fun t => ∏ k, _ ^ G t k)]
    refine prod_congr rfl fun j _ => ?_
    rw [Equiv.symm_apply_apply, (hG j).1, (hG j).2, ← hmid j, mul_zpow, mul_zpow,
      Fin.prod_univ_three]
    have h0 : z j ≠ 0 := (hz j).1
    have h2 : 1 - 1 / z j ≠ 0 := by simpa [edgeParameters] using hp j 2
    rw [zpow_sub₀ h0, zpow_sub₀ h2]
    simp only [edgeParameters, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    generalize 1 - 1 / z j = q at h2 ⊢
    field_simp
  rw [h, hν, zpow_sub₀ hneg, eq_div_iff (zpow_ne_zero _ hneg)]

/-- **The rows are the gluing equations.**  At shapes other than `0`, `1` the equations of the
rows hold exactly when the product around every edge, the omitted one too, is `1` and the loop
has holonomy `1`. -/
theorem equations_iff_gluing (h : T.HasNeumannZagierRows tet L A B ν)
    (z : ι → ℂ) (hz : ∀ j, z j ≠ 0 ∧ z j ≠ 1) :
    (∀ i, (∏ j, z j ^ A i j * (1 - 1 / z j) ^ B i j) = (-1 : ℂ) ^ ν i) ↔
      (∀ e, ∏ t, ∏ k, edgeParameters (z (tet.symm t)) k ^ T.edgeCount e t k = 1) ∧
        L.holonomy (fun t => z (tet.symm t)) = 1 := by
  classical
  obtain ⟨e, i₀, h⟩ := h
  set p : T.Edge → ℂ := fun x => ∏ t, ∏ k, edgeParameters (z (tet.symm t)) k ^ T.edgeCount x t k
  have hedge : ∀ i, i ≠ i₀ →
      ((∏ j, z j ^ A i j * (1 - 1 / z j) ^ B i j) = (-1 : ℂ) ^ ν i ↔ p (e i) = 1) := fun i hi => by
    rw [row_multiplicative i (fun t k => (T.edgeCount (e i) t k : ℤ)) 2 z hz ((h i).1 hi).1
      ((h i).1 hi).2]
    simp [p]
  have hloop : (∏ j, z j ^ A i₀ j * (1 - 1 / z j) ^ B i₀ j) = (-1 : ℂ) ^ ν i₀ ↔
      L.holonomy (fun t => z (tet.symm t)) = 1 := by
    rw [row_multiplicative i₀ (fun t k => L.cornerCount t k) 0 z hz ((h i₀).2 rfl).1
      (((h i₀).2 rfl).2.trans (zero_sub _).symm)]
    simp [CuspLoop.holonomy]
  refine ⟨fun H => ⟨fun x => ?_, hloop.1 (H i₀)⟩, fun H i => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective x
    rcases eq_or_ne i i₀ with rfl | hi
    · have hall : ∏ x, p x = 1 := by
        simp only [p]
        rw [prod_comm]
        refine prod_eq_one fun t _ => ?_
        rw [prod_comm]
        simp only [prod_pow_eq_pow_sum, sum_edgeCount, Fin.prod_univ_three]
        obtain ⟨h0, h1⟩ := hz (tet.symm t)
        have : (1 : ℂ) - z (tet.symm t) ≠ 0 := sub_ne_zero.2 h1.symm
        simp [edgeParameters]
        field_simp
        ring
      rw [Fintype.prod_eq_single (e i) fun x hx => ?_] at hall
      · exact hall
      obtain ⟨k, rfl⟩ := e.surjective x
      exact (hedge k fun hk => hx (congrArg e hk)).1 (H k)
    · exact (hedge i hi).1 (H i)
  · rcases eq_or_ne i i₀ with rfl | hi
    exacts [hloop.2 H.2, (hedge i hi).2 (H.1 _)]

/-- **The rows are the flattening conditions.**  `A f + B f'' = ν` exactly when the triples
`(f, 1 - f - f'', f'')` form a combinatorial flattening along the loop. -/
theorem flattening_iff (hT : T.IsOneCusped) (h : T.HasNeumannZagierRows tet L A B ν)
    (f f'' : ι → ℤ) :
    A.mulVec f + B.mulVec f'' = ν ↔
      T.IsCombinatorialFlattening L fun t =>
        ![f (tet.symm t), 1 - f (tet.symm t) - f'' (tet.symm t), f'' (tet.symm t)] := by
  classical
  obtain ⟨e, i₀, h⟩ := h
  set F : T.Tet → Fin 3 → ℤ := fun t =>
    ![f (tet.symm t), 1 - f (tet.symm t) - f'' (tet.symm t), f'' (tet.symm t)]
  have hF : ∀ t, ∑ k, F t k = 1 := fun t => by simp [F, Fin.sum_univ_three]; ring
  set s : T.Edge → ℤ := fun x => ∑ t, ∑ k, (T.edgeCount x t k : ℤ) * F t k
  have hedge : ∀ i, i ≠ i₀ → ((A.mulVec f + B.mulVec f'') i = ν i ↔ s (e i) = 2) := fun i hi =>
    row_additive i (fun t k => (T.edgeCount (e i) t k : ℤ)) 2 f f'' ((h i).1 hi).1 ((h i).1 hi).2
  have hloop : (A.mulVec f + B.mulVec f'') i₀ = ν i₀ ↔
      ∑ t, ∑ k, L.cornerCount t k * F t k = 0 :=
    row_additive i₀ (fun t k => L.cornerCount t k) 0 f f'' ((h i₀).2 rfl).1
      (((h i₀).2 rfl).2.trans (zero_sub _).symm)
  refine ⟨fun H => ⟨hT.1, hF, fun x => ?_, hloop.1 (congrFun H i₀)⟩, fun H => funext fun i => ?_⟩
  · show s x = 2
    obtain ⟨i, rfl⟩ := e.surjective x
    rcases eq_or_ne i i₀ with rfl | hi
    · have hall : ∑ x, (s x - 2) = 0 := by
        rw [sum_sub_distrib, sum_const, card_univ, hT.2.2.1]
        simp only [s]
        rw [sum_comm]
        have : ∀ t, ∑ x, ∑ k, (T.edgeCount x t k : ℤ) * F t k = 2 := fun t => by
          rw [sum_comm]
          simp only [← sum_mul, ← Nat.cast_sum, sum_edgeCount, Nat.cast_ofNat, ← mul_sum, hF,
            mul_one]
        simp [this]
      rw [Fintype.sum_eq_single (e i) fun x hx => ?_] at hall
      · linarith
      obtain ⟨k, rfl⟩ := e.surjective x
      exact sub_eq_zero.2 ((hedge k fun hk => hx (congrArg e hk)).1 (congrFun H k))
    · exact (hedge i hi).1 (congrFun H i)
  · rcases eq_or_ne i i₀ with rfl | hi
    exacts [hloop.2 H.2.2.2, (hedge i hi).2 (H.2.2.1 _)]

omit [Fintype ι] in
/-- In the standard quad types the first edge gives `(1 1 | -1 2)` and `η = 1`, the meridian
`(-1 -1 | 0 -1)` and `η = -1`. -/
theorem hasRows_standard : figureEight.HasNeumannZagierRows (Equiv.refl Bool) shortLoop
    (Matrix.of fun i _ => if i then -1 else 1)
    (Matrix.of fun i j => if i then (if j then -1 else 0) else if j then 2 else -1)
    (fun i => if i then -1 else 1) := by
  refine ⟨edgeRows, true, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · obtain rfl : i = false := by simpa using hi
    rw [show edgeRows false = figureEight.edge false ⟨{0, 1}, rfl⟩ from rfl]
    refine ⟨fun t => ?_, ?_⟩
    · cases t <;> simp [edgeCount_figureEight]
    · simp [edgeCount_figureEight]
  · subst hi
    refine ⟨fun t => ?_, ?_⟩
    · cases t <;> simp [cornerCount_shortLoop]
    · simp [cornerCount_shortLoop]

omit [Fintype ι] in
/-- In the quad types of Dimofte and Garoufalidis the same triangulation and meridian give their
matrices `A = (2 2; 1 1)`, `B = (1 1; 1 0)`, `η = (2, 1)`. -/
theorem hasRows_source :
    (FigureEightQuads.quad FigureEightQuads.sourceQuads).HasNeumannZagierRows finTwoEquiv
      (shortLoop.relabel 1 fun t => FigureEightQuads.shift (FigureEightQuads.sourceQuads t))
      (!![2, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) !![1, 1; 1, 0] ![2, 1] := by
  refine FigureEightQuads.hasNeumannZagierRows_quad FigureEightQuads.sourceQuads shortLoop
    finTwoEquiv (finTwoEquiv.trans (Equiv.swap false true)) 1 _ _ _ ?_ ?_
  · intro i hi; fin_cases i <;> simp +decide at hi ⊢
  · simp +decide [cornerCount_shortLoop]

omit [Fintype ι] in
/-- The loop run against its sense gives other rows. -/
theorem not_hasRows_reversed : ¬figureEight.HasNeumannZagierRows (Equiv.refl Bool) shortLoop
    (Matrix.of fun _ _ => 1)
    (Matrix.of fun i j => if i then (if j then 1 else 0) else if j then 2 else -1)
    (fun _ => 1) := by
  rintro ⟨e, i₀, h⟩
  have h₀ := ((h i₀).2 rfl).1 false
  cases i₀ <;> simp [cornerCount_shortLoop] at h₀

/-- The source's figure-eight matrices are matrices of a triangulation. -/
theorem attached_source : IsAttachedToTriangulation (!![2, 2; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ)
    !![1, 1; 1, 0] ![2, 1] :=
  FigureEightQuads.attached_dg

/-- **Neumann–Zagier**: matrices of a triangulation are the upper half of a symplectic matrix. -/
theorem symplectic_of_attached {A B : Matrix ι ι ℤ} {ν : ι → ℤ}
    (h : IsAttachedToTriangulation A B ν) :
    A * B.transpose = B * A.transpose ∧
      ∀ v : ι → ℤ, Matrix.vecMul v A = 0 → Matrix.vecMul v B = 0 → v = 0 :=
  ⟨h.mul_transpose_eq, fun _ => h.eq_zero_of_vecMul_eq_zero⟩

omit [Fintype ι] in
/-- An edge and the circle around its end, which bounds on the cusp, give no such matrices. -/
theorem not_attached_edge_twice : ¬IsAttachedToTriangulation
    (Matrix.of fun _ _ => 1 : Matrix Bool Bool ℤ) (Matrix.of fun _ t => if t then 2 else -1)
    (fun i => if i then -1 else 1) := by
  intro h
  have := congrFun (h.eq_zero_of_vecMul_eq_zero (v := fun i => if i then 1 else -1)
    (funext fun t => by simp [Matrix.vecMul, dotProduct])
    (funext fun t => by simp [Matrix.vecMul, dotProduct])) true
  simp at this

omit [Fintype ι] in
/-- Two components, all edges of one of them among the rows, give no such matrices. -/
theorem not_attached_two_components : ¬IsAttachedToTriangulation
    (Matrix.of fun i t => if i.1 = t.1 then (if i.2 then -1 else 1) else 0 :
      Matrix (Bool × Bool) (Bool × Bool) ℤ)
    (Matrix.of fun i t => if i.1 = t.1 then (if i.2 then
      (if i.1 then (if t.2 then -2 else 1) else (if t.2 then -1 else 0))
      else if t.2 then 2 else -1) else 0)
    (fun i => if i.2 then -1 else 1) := by
  intro h
  have := congrFun (h.eq_zero_of_vecMul_eq_zero (v := fun i => if i.1 then 1 else 0)
    (funext fun t => by obtain ⟨a, b⟩ := t; cases a <;> cases b <;>
      simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type])
    (funext fun t => by obtain ⟨a, b⟩ := t; cases a <;> cases b <;>
      simp [Matrix.vecMul, dotProduct, Fintype.sum_prod_type])) (true, true)
  simp at this

omit [Fintype ι] in
/-- One row at least is that of an edge, with entries of absolute value at most `2`: three times
the matrices of the figure-eight knot are none of a triangulation. -/
theorem not_attached_tripled : ¬IsAttachedToTriangulation
    (!![6, 6; 3, 3] : Matrix (Fin 2) (Fin 2) ℤ) !![3, 3; 3, 0] ![6, 3] := by
  rintro ⟨M, _, T, tet, L, -, -, e, i₀, h⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, i ≠ i₀ := exists_ne i₀
  have hc : ∀ k : Fin 3, T.edgeCount (e i) (tet 0) k ≤ 2 := fun k =>
    (single_le_sum (fun x _ => Nat.zero_le _) (mem_univ (e i))).trans (sum_edgeCount (tet 0) k).le
  have hA := (((h i).1 hi).1 0).1
  have := hc 0
  have := hc 1
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp at hA; omega

end TuraevViro.GluingRowsSanity

end
