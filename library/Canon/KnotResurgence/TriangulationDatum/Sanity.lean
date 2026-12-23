/-
Tests of Neumann–Zagier data read off from triangulations.
-/
import Canon.KnotResurgence.TriangulationDatum
import Canon.KnotResurgence.CuspLoop.Sanity
import Canon.Knot.PeripheralPair
import Canon.Lemmas.KnotResurgence.TorusLift
import Canon.Lemmas.KnotResurgence.UnknotExterior
import Canon.Lemmas.KnotResurgence.FigureEightQuads
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Canon.Lemmas.KnotResurgence.UnknotCurl
import Canon.Lemmas.FurtherTheory.KnotResurgence.MeridianPeripheral

/-!
# Tests: data of triangulations, meridian loops

* The datum of the figure-eight triangulation with respect to the short loop, at two regular
  tetrahedra; every datum solves the equations of its edges and of its loop; rows with the loop
  reversed, or a flattening that fails along the loop, are refused, and so are gluings without one
  cusp.
* In general: incidence numbers sum to `2`, so any edge may be omitted; solutions and
  flattenings are exactly what gives data; `(A B)` is symplectic; the source's example in its quad
  types; for a knot exterior a meridian loop is a curve of the kind asked.
* Winding numbers on the boundary torus are unique: the loop `(p, q)` has `(p, q)`, so a curve of
  slope `(1, k)`, `k ≠ 0`, and the parallel are no meridians; a loop meeting each triangle once
  whose middle curve winds `(±1, 0)` is a meridian loop, as on a triangulated exterior of the unknot
  the short loop around the knot; run twice it is none, and neither is a loop that winds `(-1, 0)`
  with a curl.
-/

noncomputable section

open scoped Manifold
open Finset

namespace TuraevViro.GluedTetrahedra.DatumSanity

open IdealExamples CuspLoopSanity FigureEightCusp UpperHalfSpace

/-- The datum with rows the first edge and the short loop. -/
@[reducible] def figureEightDatum : NeumannZagierDatum Bool where
  A := Matrix.of fun i _ => if i then -1 else 1
  B := Matrix.of fun i j => if i then (if j then -1 else 0) else (if j then 2 else -1)
  ν i := if i then -1 else 1
  z _ := ω
  f t := if t then 1 else 0
  f'' _ := 0
  attached := FigureEightQuads.attached_standard
  z_ne _ := ⟨ω_ne.1, ω_ne.2.1⟩
  equation i := by
    have h3 : ω ^ 3 = -1 := by linear_combination (ω + 1) * ω_sq
    have hω : 1 - 1 / ω = ω := by
      field_simp [ω_ne.1]
      linear_combination -ω_sq
    simp only [hω]
    cases i <;> simp <;> field_simp [ω_ne.1] <;> linear_combination h3
  flattening := by decide +kernel

/-- The edge of the row `false` is that of `{0, 1}`, the one omitted that of `{0, 2}`. -/
def rowEdge : Bool ≃ figureEight.Edge :=
  Equiv.ofBijective (fun b => if b then figureEight.edge false ⟨{0, 2}, rfl⟩
    else figureEight.edge false ⟨{0, 1}, rfl⟩)
    ⟨fun a b h => by
      have : figureEight.edge false ⟨{0, 1}, rfl⟩ ≠ figureEight.edge false ⟨{0, 2}, rfl⟩ := by
        rw [Ne, edge_figureEight_eq_iff]; decide
      cases a <;> cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢
      · exact absurd h this
      · exact absurd h.symm this,
    fun e => (IdealExamples.edge_cases e).elim (fun h => ⟨false, h.symm⟩) fun h => ⟨true, h.symm⟩⟩

/-- The datum of the figure-eight knot is that of its triangulation and the short loop. -/
theorem isNeumannZagierDatum_shortLoop :
    figureEight.IsNeumannZagierDatum shortLoop figureEightDatum := by
  refine ⟨isOneCusped_figureEight, FigureEightQuads.isPeripheralCurve_shortLoop,
    ⟨rowEdge, true, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩, ?_⟩
  · obtain rfl : i = false := by simpa using hi
    rw [show rowEdge false = figureEight.edge false ⟨{0, 1}, rfl⟩ from rfl]
    refine ⟨fun t => ?_, ?_⟩
    · cases t <;> simp [edgeCount_figureEight]
    · simp [edgeCount_figureEight]
  · subst hi
    refine ⟨fun t => ?_, ?_⟩
    · cases t <;> simp [cornerCount_shortLoop]
    · simp [cornerCount_shortLoop]
  · convert CuspLoopSanity.isCombinatorialFlattening_figureEight using 1
    funext t
    cases t <;> simp

/-- The datum of the figure-eight knot comes from its triangulation. -/
theorem exists_isNeumannZagierDatum :
    ∃ (L : figureEight.CuspLoop) (D : NeumannZagierDatum Bool),
      figureEight.IsNeumannZagierDatum L D ∧ D.ν = (fun i => if i then -1 else 1) ∧
        D.A = Matrix.of (fun i _ => if i then -1 else 1) ∧
        D.B = Matrix.of (fun i j => if i then (if j then -1 else 0) else (if j then 2 else -1)) ∧
        ∀ t j, L.cornerCount t j = if t then ![0, 1, 0] j else ![-1, 0, 0] j :=
  ⟨shortLoop, figureEightDatum, isNeumannZagierDatum_shortLoop, rfl, rfl, rfl,
    cornerCount_shortLoop⟩

/-- For the figure-eight triangulation and the short loop the rows leave only the choice of the
omitted edge, and from them alone `A Bᵀ` is symmetric and `(A B)` has independent rows. -/
theorem rows_of_isNeumannZagierDatum_figureEight (D : NeumannZagierDatum Bool)
    (h : figureEight.IsNeumannZagierDatum shortLoop D) :
    ∃ (i₀ : Bool) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      D.A = Matrix.of (fun i _ => if i = i₀ then -1 else ε) ∧
      D.B = Matrix.of (fun i t => if i = i₀ then (if t then -1 else 0)
        else ε * (if t then 2 else -1)) ∧
      D.ν = (fun i => if i = i₀ then -1 else ε) ∧
      D.A * D.B.transpose = D.B * D.A.transpose ∧
      ∀ v : Bool → ℤ, Matrix.vecMul v D.A = 0 → Matrix.vecMul v D.B = 0 → v = 0 := by
  obtain ⟨-, -, ⟨e, i₀, h⟩, -⟩ := h
  suffices key : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      D.A = Matrix.of (fun i _ => if i = i₀ then -1 else ε) ∧
      D.B = Matrix.of (fun i t => if i = i₀ then (if t then -1 else 0)
        else ε * (if t then 2 else -1)) ∧
      D.ν = (fun i => if i = i₀ then -1 else ε) by
    obtain ⟨ε, hε, hA, hB, hν⟩ := key
    refine ⟨i₀, ε, hε, hA, hB, hν, ?_, fun v h1 h2 => ?_⟩
    · rw [hA, hB]
      ext i j
      cases i₀ <;> cases i <;> cases j <;> simp [Matrix.mul_apply] <;> ring
    · rw [hA] at h1
      rw [hB] at h2
      have a := congrFun h1 false
      have b := congrFun h2 false
      have c := congrFun h2 true
      rcases hε with rfl | rfl <;> cases i₀ <;> funext i <;> cases i <;>
        simp [Matrix.vecMul, dotProduct] at a b c ⊢ <;> omega
  have ef := IdealExamples.edge_cases (e (!i₀))
  have a := ((h (!i₀)).1 (by simp)).1
  have b := ((h (!i₀)).1 (by simp)).2
  have c := ((h i₀).2 rfl).1
  have d := ((h i₀).2 rfl).2
  have hne : ∀ i, i ≠ i₀ → i = !i₀ := fun i hi => by cases i <;> cases i₀ <;> simp_all
  have hA : ∀ t, D.A i₀ t = -1 ∧ D.B i₀ t = if t then -1 else 0 := fun t => by
    have := c t
    cases t <;> simp [cornerCount_shortLoop] at this <;> simp [this]
  have hν : D.ν i₀ = -1 := by simp [d, cornerCount_shortLoop]
  rcases ef with ef | ef
  on_goal 1 => refine ⟨1, .inl rfl, ?_, ?_, ?_⟩
  on_goal 4 => refine ⟨-1, .inr rfl, ?_, ?_, ?_⟩
  all_goals first | (refine Matrix.ext fun i t => ?_) | (funext i)
  all_goals rcases eq_or_ne i i₀ with rfl | hi
  all_goals first
    | (simp [hA, hν]; done)
    | (have a := a t; cases t <;> simp [ef, edgeCount_figureEight] at a <;>
        simp [hne i hi, a]; done)
    | (simp [ef, edgeCount_figureEight] at b; simp [hne i hi, b]; done)

/-- The exponents after the middle parameter is eliminated. -/
theorem prod_edgeParameters {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (G : Fin 3 → ℤ) :
    ∏ j, edgeParameters z j ^ G j =
      (-1) ^ G 1 * (z ^ (G 0 - G 1) * (1 - 1 / z) ^ (G 2 - G 1)) := by
  have h2 : 1 - 1 / z ≠ 0 := sub_ne_zero.2 fun h => h1 (by field_simp at h; exact h)
  have h3 : 1 / (1 - z) = -1 * (z * (1 - 1 / z))⁻¹ := by
    have : z * (1 - 1 / z) = z - 1 := by field_simp
    rw [this, ← neg_sub z 1, one_div, inv_neg, neg_one_mul]
  simp only [edgeParameters, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [h3, mul_zpow, inv_zpow, mul_zpow, zpow_sub₀ h0, zpow_sub₀ h2, mul_inv, div_eq_mul_inv,
    div_eq_mul_inv]
  ring

/-- The source's meaning of a datum: at its shapes the parameters around every edge but the
omitted one and the holonomy of the loop are `1`. -/
theorem equations_of_isNeumannZagierDatum {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    [DecidableEq T.Tet] {L : T.CuspLoop} {D : NeumannZagierDatum T.Tet}
    (h : T.IsNeumannZagierDatum L D) :
    (∃ e₀, ∀ e ≠ e₀, ∏ t, ∏ j, edgeParameters (D.z t) j ^ T.edgeCount e t j = 1) ∧
      L.holonomy D.z = 1 := by
  obtain ⟨-, -, ⟨e, t₀, h⟩, -⟩ := h
  have key : ∀ (G : T.Tet → Fin 3 → ℤ) (i : T.Tet) (c : ℤ),
      (∀ t, D.A i t = G t 0 - G t 1 ∧ D.B i t = G t 2 - G t 1) →
      D.ν i = c - ∑ t, G t 1 → ∏ t, ∏ j, edgeParameters (D.z t) j ^ G t j = (-1) ^ c := by
    intro G i c hG hν
    have hp : ∏ t, (-1 : ℂ) ^ G t 1 = (-1) ^ ∑ t, G t 1 := by
      classical
      induction (univ : Finset T.Tet) using Finset.induction with
      | empty => simp
      | insert t u ht ih =>
        rw [prod_insert ht, sum_insert ht, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have hz := D.equation i
    simp only [(hG _).1, (hG _).2] at hz
    simp only [prod_edgeParameters (D.z_ne _).1 (D.z_ne _).2]
    rw [prod_mul_distrib, hp, hz, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), hν]
    congr 1
    ring
  refine ⟨⟨e t₀, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective x
    have hi := (h i).1 fun hi => hx (congrArg e hi)
    have := key (fun t j => T.edgeCount (e i) t j) i 2 hi.1 hi.2
    simpa using this
  · have hi := (h t₀).2 rfl
    simpa [CuspLoop.holonomy] using
      key (fun t j => L.cornerCount t j) t₀ 0 hi.1 (by rw [hi.2, zero_sub])

/-- The row of the loop has the sign of the loop. -/
theorem not_isNeumannZagierDatum_of_reversed (D : NeumannZagierDatum Bool)
    (hA : D.A = Matrix.of fun _ _ => 1)
    (hB : D.B = Matrix.of fun i j => if i then (if j then 1 else 0) else (if j then 2 else -1)) :
    ¬figureEight.IsNeumannZagierDatum shortLoop D := by
  rintro ⟨-, -, ⟨e, t₀, h⟩, -⟩
  have h₀ := ((h t₀).2 rfl).1 false
  cases t₀ <;> simp [hA, hB, cornerCount_shortLoop] at h₀

/-- The flattening must vanish along the loop of the datum: `(0, 1, 0)` and `(-1, 1, 1)` solve the
equations of the edges, but are refused. -/
theorem not_isNeumannZagierDatum_of_flattening (D : NeumannZagierDatum Bool)
    (hf : D.f = fun t => if t then -1 else 0) (hf' : D.f'' = fun t => if t then 1 else 0) :
    ¬figureEight.IsNeumannZagierDatum shortLoop D := by
  rintro ⟨-, -, -, h⟩
  have := h.2.2.2
  simp [cornerCount_shortLoop, hf, hf', Fin.sum_univ_three] at this

/-- The loop of a datum is a peripheral simple closed curve: the circle around the end of an edge,
which bounds on the cusp, gives none. -/
theorem not_isNeumannZagierDatum_linkingLoop (D : NeumannZagierDatum Bool) :
    ¬figureEight.IsNeumannZagierDatum (linkingLoop true) D :=
  fun h => h.2.1.2 FigureEightQuads.flux_linkingLoop_mem

/-- The meridian run twice, which has no simple curve, gives none. -/
theorem not_isNeumannZagierDatum_twice (D : NeumannZagierDatum Bool) :
    ¬figureEight.IsNeumannZagierDatum shortLoop.twice D := fun h => by
  obtain ⟨x, γ, hγ⟩ := h.2.1.1
  exact CuspLoop.not_isSimpleRealization_twice (fun i => decide (Equiv.Perm.sign (shortLoop.step i).2 = 1))
    (fun i => (CuspLoop.corner_succ_iff FigureEightCusp.isOrientedIdeal_figureEight shortLoop i).trans
      (by rcases Int.units_eq_one_or (Equiv.Perm.sign (shortLoop.step i).2) with a | a <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign (shortLoop.step (i + 1)).2) with b | b <;>
        simp [a, b])) γ hγ

/-- No datum comes from a triangulation that is not oriented. -/
theorem not_isNeumannZagierDatum_doubled (L : doubled.CuspLoop)
    (D : NeumannZagierDatum Bool) : ¬doubled.IsNeumannZagierDatum L D := fun h =>
  not_isOneCusped_doubled h.1

/-- None comes from two components, though their edges can index the rows. -/
theorem not_isNeumannZagierDatum_twoCopies [DecidableEq TwoCopies.gluing.Tet]
    (L : TwoCopies.gluing.CuspLoop) (D : NeumannZagierDatum TwoCopies.gluing.Tet) :
    ¬TwoCopies.gluing.IsNeumannZagierDatum L D :=
  fun h => not_isOneCusped_disconnected.1.1 h.1

/-- **Neumann–Zagier**: for every one-cusped triangulation and peripheral curve the rows alone
make `A Bᵀ` symmetric and `(A B)` of full rank. -/
theorem symplectic_of_hasNeumannZagierRows {M : Type} [TopologicalSpace M]
    {T : GluedTetrahedra M} {ι : Type*} [Fintype ι] {tet : ι ≃ T.Tet} {L : T.CuspLoop}
    {A B : Matrix ι ι ℤ} {ν : ι → ℤ} (hT : T.IsOneCusped) (hL : L.IsPeripheralCurve)
    (h : T.HasNeumannZagierRows tet L A B ν) :
    A * B.transpose = B * A.transpose ∧
      ∀ v : ι → ℤ, Matrix.vecMul v A = 0 → Matrix.vecMul v B = 0 → v = 0 :=
  have h' : IsAttachedToTriangulation A B ν := ⟨M, _, T, tet, L, hT, hL, h⟩
  ⟨h'.mul_transpose_eq, fun _ => h'.eq_zero_of_vecMul_eq_zero⟩

/-- Every tetrahedron has two edges with each parameter, so the incidence numbers add up to `2`
over the edges of the triangulation, as in the source. -/
theorem sum_edgeCount {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (t : T.Tet)
    (j : Fin 3) : ∑ e, T.edgeCount e t j = 2 := by
  classical
  have h2 : ∀ j : Fin 3, #{s : TetEdge | s.parameterIndex = j} = 2 := by decide +kernel
  refine Eq.trans ?_ (h2 j)
  rw [card_eq_sum_card_fiberwise (f := T.edge t) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun e _ => ?_
  rw [edgeCount, filter_filter]
  simp only [and_comm]

/-- So the equation of the omitted edge follows from the others: at the shapes of a datum every
edge of the triangulation has product `1`. -/
theorem all_edge_equations_of_isNeumannZagierDatum {M : Type*} [TopologicalSpace M]
    {T : GluedTetrahedra M} [DecidableEq T.Tet] {L : T.CuspLoop} {D : NeumannZagierDatum T.Tet}
    (h : T.IsNeumannZagierDatum L D) (e : T.Edge) :
    ∏ t, ∏ j, edgeParameters (D.z t) j ^ T.edgeCount e t j = 1 := by
  classical
  obtain ⟨⟨e₀, hne⟩, -⟩ := equations_of_isNeumannZagierDatum h
  have hall : ∏ e, ∏ t, ∏ j, edgeParameters (D.z t) j ^ T.edgeCount e t j = 1 := by
    rw [prod_comm]
    refine prod_eq_one fun t _ => ?_
    rw [prod_comm]
    simp only [prod_pow_eq_pow_sum, sum_edgeCount, prod_pow]
    have h0 := (D.z_ne t).1
    have h1 : 1 - D.z t ≠ 0 := sub_ne_zero.2 fun h => (D.z_ne t).2 h.symm
    have hp : ∏ j, edgeParameters (D.z t) j = -1 := by
      simp only [edgeParameters, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      field_simp
      ring
    rw [hp]
    norm_num
  rw [prod_eq_single e₀ (fun x _ hx => hne x hx) (by simp)] at hall
  rcases eq_or_ne e e₀ with rfl | he
  · exact hall
  · exact hne e he

/-- Conversely, the data of the source give a datum whichever edge is omitted: shapes that solve
the equations of the other edges and of the curve, and a flattening along the curve. -/
theorem exists_isNeumannZagierDatum_of_solution {M : Type} [TopologicalSpace M]
    {T : GluedTetrahedra M} [DecidableEq T.Tet] (hT : T.IsOneCusped) {L : T.CuspLoop}
    (hL : L.IsPeripheralCurve) (e₁ : T.Edge) {z : T.Tet → ℂ} (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (heq : ∀ e ≠ e₁, ∏ t, ∏ j, edgeParameters (z t) j ^ T.edgeCount e t j = 1)
    (hH : L.holonomy z = 1) {F : T.Tet → Fin 3 → ℤ} (hF : T.IsCombinatorialFlattening L F) :
    ∃ D : NeumannZagierDatum T.Tet, T.IsNeumannZagierDatum L D ∧ D.z = z ∧
      (∀ t, D.f t = F t 0 ∧ D.f'' t = F t 2) ∧
      ∀ e ≠ e₁, ∃ i, ∀ t, D.A i t = (T.edgeCount e t 0 : ℤ) - T.edgeCount e t 1 ∧
        D.B i t = (T.edgeCount e t 2 : ℤ) - T.edgeCount e t 1 := by
  classical
  let ε : T.Tet ≃ T.Edge := Fintype.equivOfCardEq hT.2.2.1.symm
  let i₀ := ε.symm e₁
  let G : T.Tet → T.Tet → Fin 3 → ℤ := fun i t j =>
    if i = i₀ then L.cornerCount t j else (T.edgeCount (ε i) t j : ℤ)
  let c : T.Tet → ℤ := fun i => if i = i₀ then 0 else 2
  let A : Matrix T.Tet T.Tet ℤ := Matrix.of fun i t => G i t 0 - G i t 1
  let B : Matrix T.Tet T.Tet ℤ := Matrix.of fun i t => G i t 2 - G i t 1
  let ν : T.Tet → ℤ := fun i => c i - ∑ t, G i t 1
  have hrows : T.HasNeumannZagierRows (Equiv.refl T.Tet) L A B ν :=
    ⟨ε, i₀, fun i => ⟨fun hi => by simp [A, B, ν, G, c, hi], fun hi => by simp [A, B, ν, G, c, hi]⟩⟩
  have hne : ∀ i ≠ i₀, ε i ≠ e₁ := fun i hi h => hi ((ε.eq_symm_apply).2 h)
  have hprod : ∀ i, ∏ t, ∏ j, edgeParameters (z t) j ^ G i t j = 1 := fun i => by
    by_cases hi : i = i₀
    · simpa [G, hi, CuspLoop.holonomy] using hH
    · simpa [G, hi] using heq _ (hne i hi)
  have hpow : ∀ g : T.Tet → ℤ, ∏ t, (-1 : ℂ) ^ g t = (-1) ^ ∑ t, g t := fun g => by
    induction (univ : Finset T.Tet) using Finset.induction with
    | empty => simp
    | insert t u ht ih =>
      rw [prod_insert ht, sum_insert ht, ih, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have hequation : ∀ i, ∏ t, z t ^ A i t * (1 - 1 / z t) ^ B i t = (-1 : ℂ) ^ ν i := fun i => by
    have h := hprod i
    simp only [prod_edgeParameters (hz _).1 (hz _).2] at h
    rw [prod_mul_distrib, hpow] at h
    have hc : (-1 : ℂ) ^ c i = 1 := by by_cases hi : i = i₀ <;> simp [c, hi]
    simp only [A, B, ν, Matrix.of_apply]
    rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), hc, one_div]
    exact eq_inv_of_mul_eq_one_right h
  have hflat : A.mulVec (fun t => F t 0) + B.mulVec (fun t => F t 2) = ν := by
    funext i
    have hs : ∑ t, ∑ j, G i t j * F t j = c i := by
      by_cases hi : i = i₀
      · simpa [G, c, hi] using hF.2.2.2
      · simpa [G, c, hi] using hF.2.2.1 (ε i)
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ν, A, B, Matrix.of_apply]
    rw [← hs, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    have h1 := hF.2.1 t
    simp only [Fin.sum_univ_three] at h1 ⊢
    linear_combination -(G i t 1) * h1
  refine ⟨⟨A, B, ν, z, fun t => F t 0, fun t => F t 2,
      ⟨M, _, T, Equiv.refl _, L, hT, hL, hrows⟩, hz, hequation, hflat⟩,
    ⟨hT, hL, hrows, ?_⟩, rfl, fun t => ⟨rfl, rfl⟩, fun e he => ⟨ε.symm e, fun t => ?_⟩⟩
  · convert hF using 1
    funext t j
    have h1 := hF.2.1 t
    simp only [Fin.sum_univ_three] at h1
    fin_cases j <;> simp <;> omega
  · have : ε.symm e ≠ i₀ := fun h => he (ε.symm.injective h)
    simp [A, B, G, this]

/-- The omitted edge is no extra datum: from a datum one is got omitting any other edge, with the
same shapes and flattening. -/
theorem exists_isNeumannZagierDatum_omitting {M : Type} [TopologicalSpace M]
    {T : GluedTetrahedra M} [DecidableEq T.Tet] {L : T.CuspLoop} {D : NeumannZagierDatum T.Tet}
    (h : T.IsNeumannZagierDatum L D) (e₁ : T.Edge) :
    ∃ D' : NeumannZagierDatum T.Tet, T.IsNeumannZagierDatum L D' ∧ D'.z = D.z ∧
      D'.f = D.f ∧ D'.f'' = D.f'' ∧
      ∀ e ≠ e₁, ∃ i, ∀ t, D'.A i t = (T.edgeCount e t 0 : ℤ) - T.edgeCount e t 1 ∧
        D'.B i t = (T.edgeCount e t 2 : ℤ) - T.edgeCount e t 1 := by
  obtain ⟨D', hD', hz, hf, he⟩ := exists_isNeumannZagierDatum_of_solution h.1 h.2.1 e₁ D.z_ne
    (fun e _ => all_edge_equations_of_isNeumannZagierDatum h e)
    (equations_of_isNeumannZagierDatum h).2 h.2.2.2
  exact ⟨D', hD', hz, funext fun t => (hf t).1, funext fun t => (hf t).2, he⟩

/-- **Neumann–Zagier** for the data of every triangulation: `A Bᵀ` is symmetric and `(A B)` has
full rank. -/
theorem symplectic_of_isNeumannZagierDatum {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    [DecidableEq T.Tet] {L : T.CuspLoop} {D : NeumannZagierDatum T.Tet}
    (_h : T.IsNeumannZagierDatum L D) :
    D.A * D.B.transpose = D.B * D.A.transpose ∧
      ∀ v : T.Tet → ℤ, Matrix.vecMul v D.A = 0 → Matrix.vecMul v D.B = 0 → v = 0 :=
  ⟨D.mul_transpose_eq, D.full_rank⟩

/-- The source's datum of the figure-eight knot, in its quad types, with its edge and meridian:
`A = (2 2; 1 1)`, `B = (1 1; 1 0)`, `η = (2, 1)`, shapes `exp (π i / 3)` and flattening
`(0, 1, 0; 1, 0, 0)`. -/
@[reducible] def sourceDatum : NeumannZagierDatum Bool where
  A := Matrix.of fun i _ => if i then 1 else 2
  B := Matrix.of fun i j => if i then (if j then 0 else 1) else 1
  ν i := if i then 1 else 2
  z _ := ω
  f t := if t then 1 else 0
  f'' _ := 0
  attached := by
    refine ⟨_, inferInstance, FigureEightQuads.quad FigureEightQuads.sourceQuads, Equiv.refl Bool,
      shortLoop.relabel 1 fun t => FigureEightQuads.shift (FigureEightQuads.sourceQuads t),
      FigureEightQuads.isOneCusped_quad _,
      FigureEightQuads.isPeripheralCurve_relabel FigureEightQuads.sourceQuads
        FigureEightQuads.shortLoop_spec.1 FigureEightQuads.shortLoop_spec.2,
      FigureEightQuads.hasNeumannZagierRows_quad FigureEightQuads.sourceQuads shortLoop
        (Equiv.refl Bool) (Equiv.swap false true) true _ _ _ ?_ ?_⟩
    · intro i hi; cases i <;> simp +decide at hi ⊢
    · simp +decide [cornerCount_shortLoop]
  z_ne _ := ⟨ω_ne.1, ω_ne.2.1⟩
  equation i := by
    have h3 : ω ^ 3 = -1 := by linear_combination (ω + 1) * ω_sq
    have hω : 1 - 1 / ω = ω := by
      field_simp [ω_ne.1]
      linear_combination -ω_sq
    simp only [hω]
    cases i <;> simp
    · right; linear_combination h3
    · linear_combination h3
  flattening := by decide +kernel

/-- On the triangulation with the source's quad types, along the meridian, the source's matrices
and flattening are a datum. -/
theorem isNeumannZagierDatum_sourceDatum :
    (FigureEightQuads.quad FigureEightQuads.sourceQuads).IsNeumannZagierDatum
      (shortLoop.relabel 1 fun t => FigureEightQuads.shift (FigureEightQuads.sourceQuads t))
      sourceDatum := by
  refine ⟨FigureEightQuads.isOneCusped_quad _,
    FigureEightQuads.isPeripheralCurve_relabel FigureEightQuads.sourceQuads
      FigureEightQuads.shortLoop_spec.1 FigureEightQuads.shortLoop_spec.2,
    FigureEightQuads.hasNeumannZagierRows_quad FigureEightQuads.sourceQuads shortLoop
      (Equiv.refl Bool) (Equiv.swap false true) true _ _ _ ?_ ?_,
    (FigureEightQuads.isOneCusped_quad _).1, ?_, ?_, ?_⟩
  · intro i hi; cases i <;> simp +decide at hi ⊢
  · simp +decide [cornerCount_shortLoop]
  · intro t; cases t <;> simp [Fin.sum_univ_three]
  · intro e
    obtain ⟨b, rfl⟩ := (FigureEightQuads.quadEdge FigureEightQuads.sourceQuads).surjective e
    simp only [FigureEightQuads.edgeCount_quad]
    cases b <;> simp +decide
  · simp only [FigureEightQuads.cornerCount_quad]
    simp +decide [Fin.sum_univ_three, cornerCount_shortLoop]

/-- The curve matters: the datum of the short loop is none of the loop through eight triangles. -/
theorem not_isNeumannZagierDatum_eightLoop :
    ¬figureEight.IsNeumannZagierDatum FigureEightQuads.eightLoop figureEightDatum := by
  rintro ⟨-, -, ⟨e, t₀, h⟩, -⟩
  have h₀ := ((h t₀).2 rfl).1 false
  cases t₀ <;> simp +decide [CuspLoop.cornerCount, Fin.sum_univ_succ] at h₀

end TuraevViro.GluedTetrahedra.DatumSanity

namespace Knot.Tube.TriangulationDatumSanity

open TuraevViro.GluedTetrahedra

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {N : Tube K}
  {T : TuraevViro.GluedTetrahedra ↥N.exterior}

/-- **The source's case**: for the exterior of a knot and a meridian loop the condition on the
curve holds by itself, and a datum is one read off from the edges and the meridian. -/
theorem isNeumannZagierDatum_iff_of_isMeridianLoop [DecidableEq T.Tet] {L : T.CuspLoop}
    {D : NeumannZagierDatum T.Tet} (hL : N.IsMeridianLoop T L) :
    T.IsNeumannZagierDatum L D ↔ T.IsOneCusped ∧
      T.HasNeumannZagierRows (Equiv.refl T.Tet) L D.A D.B D.ν ∧
      T.IsCombinatorialFlattening L fun t => ![D.f t, 1 - D.f t - D.f'' t, D.f'' t] :=
  ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1,
    FurtherTheory.KnotResurgence.isPeripheralCurve_of_isMeridianLoop h.1 hL, h.2.1, h.2.2⟩⟩

/-- So on a one-cusped triangulation of a knot exterior every meridian loop, solution of the edge
and meridian equations and flattening along the meridian gives a datum, whichever edge is
omitted. -/
theorem exists_isNeumannZagierDatum_of_isMeridianLoop [DecidableEq T.Tet] (hT : T.IsOneCusped)
    {L : T.CuspLoop} (hL : N.IsMeridianLoop T L) (e₁ : T.Edge) {z : T.Tet → ℂ}
    (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (heq : ∀ e, ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ T.edgeCount e t j = 1)
    (hH : L.holonomy z = 1) {F : T.Tet → Fin 3 → ℤ} (hF : T.IsCombinatorialFlattening L F) :
    ∃ D : NeumannZagierDatum T.Tet, T.IsNeumannZagierDatum L D ∧ D.z = z :=
  let ⟨D, hD, h, _⟩ := DatumSanity.exists_isNeumannZagierDatum_of_solution hT
    (FurtherTheory.KnotResurgence.isPeripheralCurve_of_isMeridianLoop hT hL) e₁ hz
    (fun e _ => heq e) hH hF
  ⟨D, hD, h⟩

/-- A loop that meets each truncation triangle once is a meridian loop when the curve through the
middles of the sides is a meridian path. -/
theorem isMeridianLoop_of_injective {L : T.CuspLoop}
    (hinj : Function.Injective fun i => ((L.step i).1, (L.step i).2 0)) {x : ↥N.exterior}
    {γ : Path x x} (hγ : L.IsRealization γ)
    (hw : N.IsMeridianPath (γ.map continuous_subtype_val)) : N.IsMeridianLoop T L :=
  ⟨x, γ, CuspLoop.isSimpleRealization_of_injective hinj hγ, hw⟩

/-- A meridian loop has a simple curve that does not wind along the knot, and winds once around
it. -/
theorem winding_of_isMeridianLoop {L : T.CuspLoop} (h : N.IsMeridianLoop T L) :
    ∃ (x : ↥N.exterior) (γ : Path x x), L.IsSimpleRealization γ ∧
      ∃ p : ℤ, (p = 1 ∨ p = -1) ∧ N.HasWinding (γ.map continuous_subtype_val) p 0 := by
  obtain ⟨x, γ, hγ, hw⟩ := h
  exact ⟨x, γ, hγ, hw.elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨-1, .inr rfl, h⟩⟩

/-- The loop `(p, q)` on the boundary torus winds `p` times around the knot and `q` along it. -/
theorem hasWinding_torusLoop (N : Tube K) (p q : ℤ) :
    N.HasWinding ((N.torusLoop 0 p q).map continuous_subtype_val) p q := by
  refine ⟨⟨fun s => q * (2 * Real.pi * s), by fun_prop⟩,
    ⟨fun s => p * (2 * Real.pi * s), by fun_prop⟩, by simp, by simp, fun s => ?_⟩
  show N 0 (_, _) = N 0 (_, _)
  simp only [ContinuousMap.coe_mk, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]

/-- A constant path on the boundary torus has winding numbers zero. -/
theorem hasWinding_refl (N : Tube K) : N.HasWinding (Path.refl (N 0 (0, 1))) 0 0 :=
  ⟨0, 0, by simp, by simp, fun s => by simp⟩

/-- The winding numbers of a closed path on the boundary torus are unique. -/
theorem hasWinding_unique {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {γ : Path x x}
    {p q p' q' : ℤ} (h : N.HasWinding γ p q) (h' : N.HasWinding γ p' q') : p = p' ∧ q = q' := by
  obtain ⟨a, b, ha, hb, hγ⟩ := h
  obtain ⟨a', b', ha', hb', hγ'⟩ := h'
  obtain ⟨A, B⟩ := N.sub_eq_sub_of_lift 0 a b a' b' fun s => (hγ s).symm.trans (hγ' s)
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  exact ⟨Int.cast_injective (mul_right_cancel₀ hp (hb.symm.trans (B.trans hb'))),
    Int.cast_injective (mul_right_cancel₀ hp (ha.symm.trans (A.trans ha')))⟩

/-- The meridian of the tube and its reverse are meridian paths. -/
theorem isMeridianPath_torusLoop (N : Tube K) :
    N.IsMeridianPath ((N.torusLoop 0 1 0).map continuous_subtype_val) ∧
      N.IsMeridianPath ((N.torusLoop 0 (-1) 0).map continuous_subtype_val) :=
  ⟨.inl (hasWinding_torusLoop N 1 0), .inr (hasWinding_torusLoop N (-1) 0)⟩

/-- A based loop with winding numbers `(p, q)` is homotopic in the complement of the knot to the
loop `(p, q)` of the boundary torus: for `(±1, 0)` its class is the meridian class of the tube or
its inverse. -/
theorem homotopic_torusLoop_of_hasWinding (N : Tube K) (γ : Path (N.basePoint 0) (N.basePoint 0))
    {p q : ℤ} (h : N.HasWinding (γ.map continuous_subtype_val) p q) :
    γ.Homotopic (N.torusLoop 0 p q) := by
  obtain ⟨a, b, ha, hb, hγ⟩ := h
  have hper : ∀ (k : ℤ) (t : ℝ) (w : ℂ), N 0 (t + k * (2 * Real.pi), w) = N 0 (t, w) :=
    fun k t w => (Function.Periodic.int_mul (f := fun t => N 0 (t, w))
      (fun t => N.periodic 0 t w) k) t
  have h0 : N 0 (a 0, Complex.exp (b 0 * Complex.I)) = N 0 (0, 1) := by
    exact (hγ 0).symm.trans (congrArg Subtype.val γ.source)
  obtain ⟨-, hw, k, hk⟩ := N.injective h0
  have ha0 : a 0 = k * (2 * Real.pi) := by simpa using hk
  let A : unitInterval × unitInterval → ℝ := fun x =>
    (1 - (x.1 : ℝ)) * a x.2 + (x.1 : ℝ) * (a 0 + q * (2 * Real.pi * x.2))
  let B : unitInterval × unitInterval → ℝ := fun x =>
    (1 - (x.1 : ℝ)) * b x.2 + (x.1 : ℝ) * (b 0 + p * (2 * Real.pi * x.2))
  refine ⟨{ toFun := fun x => ⟨N 0 (A x, Complex.exp (B x * Complex.I)),
              N.mem_complement 0 _ (Complex.exp_ne_zero _)⟩
            continuous_toFun := Continuous.subtype_mk ((N.contMDiff 0).continuous.comp (by
              fun_prop)) _
            map_zero_left := fun s => Subtype.ext (by simpa [A, B] using (hγ s).symm)
            map_one_left := fun s => Subtype.ext ?_
            prop' := fun u s hs => Subtype.ext ?_ }⟩
  · show N 0 (A (1, s), _) = N 0 (_, _)
    have e : Complex.exp (B (1, s) * Complex.I) =
        Complex.exp ((p : ℂ) * (2 * Real.pi * (s : ℝ)) * Complex.I) := by
      simp only [B, Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul, Complex.ofReal_add,
        add_mul, Complex.exp_add, hw, Complex.ofReal_mul, Complex.ofReal_intCast,
        Complex.ofReal_ofNat]
    rw [e, show A (1, s) = (q : ℝ) * (2 * Real.pi * s) + k * (2 * Real.pi) by
      simp [A, ha0]; ring]
    exact hper k _ _
  · have e : A (u, s) = a s ∧ B (u, s) = b s := by
      rcases hs with rfl | rfl
      · simp [A, B]; constructor <;> ring
      · have : a 1 = a 0 + q * (2 * Real.pi) ∧ b 1 = b 0 + p * (2 * Real.pi) :=
          ⟨by linarith, by linarith⟩
        simp [A, B, this]; constructor <;> ring
    show N 0 (A (u, s), Complex.exp (B (u, s) * Complex.I)) = _
    rw [e.1, e.2]
    exact (hγ s).symm

/-- On the boundary torus the curves of slope `(1, k)`, `k ≠ 0`, are no meridians, also for the
unknot. -/
theorem not_hasWinding_torusLoop (N : Tube K) {k : ℤ} (hk : k ≠ 0) :
    ¬N.HasWinding ((N.torusLoop 0 1 k).map continuous_subtype_val) 1 0 := fun h =>
  hk (hasWinding_unique (hasWinding_torusLoop N 1 k) h).2

/-- The parallel is no meridian, and neither is a constant path. -/
theorem not_hasWinding_parallel (N : Tube K) :
    ¬N.HasWinding ((N.torusLoop 0 0 1).map continuous_subtype_val) 1 0 ∧
      ¬N.HasWinding (Path.refl (N 0 (0, 1))) 1 0 :=
  ⟨fun h => zero_ne_one (hasWinding_unique (hasWinding_torusLoop N 0 1) h).1,
    fun h => zero_ne_one (hasWinding_unique (hasWinding_refl N) h).1⟩

/-- The curves that a meridian loop stands for: a meridian loop has a simple curve whose winding
numbers are `(±1, 0)` and no others; among the standard curves of the torus of any tube the
meridian and its reverse are meridians, while no curve of slope `(1, k)`, `k ≠ 0`, no parallel,
no meridian run twice and no constant path is one. -/
theorem meridianLoop_classes : ∀ {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (N : Tube K),
      (∀ (T : TuraevViro.GluedTetrahedra ↥N.exterior) (L : T.CuspLoop), N.IsMeridianLoop T L →
        ∃ (x : ↥N.exterior) (γ : Path x x), L.IsSimpleRealization γ ∧
          ∀ p q : ℤ, N.HasWinding (γ.map continuous_subtype_val) p q →
            (p = 1 ∨ p = -1) ∧ q = 0) ∧
      (∀ p q : ℤ, N.HasWinding ((N.torusLoop 0 p q).map continuous_subtype_val) p q) ∧
      (N.IsMeridianPath ((N.torusLoop 0 1 0).map continuous_subtype_val) ∧
        N.IsMeridianPath ((N.torusLoop 0 (-1) 0).map continuous_subtype_val)) ∧
      (∀ k : ℤ, k ≠ 0 → ¬N.IsMeridianPath ((N.torusLoop 0 1 k).map continuous_subtype_val)) ∧
      ¬N.IsMeridianPath ((N.torusLoop 0 0 1).map continuous_subtype_val) ∧
      ¬N.IsMeridianPath ((N.torusLoop 0 2 0).map continuous_subtype_val) ∧
      ¬N.IsMeridianPath (Path.refl (N 0 (0, 1))) := by
  intro K N
  have key : ∀ (p q : ℤ) {x} {γ : Path x x}, N.HasWinding γ p q → N.IsMeridianPath γ →
      (p = 1 ∨ p = -1) ∧ q = 0 := fun p q _ _ h hm => hm.elim
    (fun h' => ⟨.inl (hasWinding_unique h h').1, (hasWinding_unique h h').2⟩)
    fun h' => ⟨.inr (hasWinding_unique h h').1, (hasWinding_unique h h').2⟩
  refine ⟨fun T L ⟨x, γ, hγ, hm⟩ => ⟨x, γ, hγ, fun p q h => key p q h hm⟩,
    hasWinding_torusLoop N, isMeridianPath_torusLoop N,
    fun k hk h => hk (key 1 k (hasWinding_torusLoop N 1 k) h).2, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · exact one_ne_zero (key 0 1 (hasWinding_torusLoop N 0 1) h).2
  · simpa using (key 2 0 (hasWinding_torusLoop N 2 0) h).1
  · simpa using (key 0 0 (hasWinding_refl N) h).1

/-- A loop run through twice is no meridian loop, its hands being consistent around it: it has no
simple curve. -/
theorem not_isMeridianLoop_twice {L : T.CuspLoop} (ε : Fin (L.n + 1) → Bool)
    (hε : ∀ i, T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 1) =
      (L.step (i + 1)).2 1 ↔ ε (i + 1) = ε i) : ¬N.IsMeridianLoop T L.twice :=
  fun ⟨_, γ, hγ, _⟩ => CuspLoop.not_isSimpleRealization_twice ε hε γ hγ

/-- A meridian loop: on the exterior of the standard tube of the great circle, triangulated with
four tetrahedra, a loop of two steps. -/
theorem exists_isMeridianLoop :
    ∃ (T : TuraevViro.GluedTetrahedra ↥(Knot.SphereTube.tube 0).exterior) (L : T.CuspLoop),
      L.n = 1 ∧ (Knot.SphereTube.tube 0).IsMeridianLoop T L := by
  let a : C(unitInterval, ℝ) := ContinuousMap.const _ (Real.pi / 2)
  let b : C(unitInterval, ℝ) := ⟨fun s => Real.pi + (1 : ℤ) * (2 * Real.pi * (s : ℝ)), by fun_prop⟩
  suffices hs : ∀ s, (TuraevViro.UnknotExterior.meridianPath.map continuous_subtype_val) s =
      (Knot.SphereTube.tube 0) 0 (a s, Complex.exp (b s * Complex.I)) from
    ⟨TuraevViro.UnknotExterior.triangulation, TuraevViro.UnknotExterior.meridian, rfl,
      isMeridianLoop_of_injective (by decide) TuraevViro.UnknotExterior.isRealization_meridianPath
        (Or.inl ⟨a, b, by simp [a], by simp [b], hs⟩)⟩
  intro s
  simp only [a, b, Int.cast_one, one_mul, ContinuousMap.const_apply, ContinuousMap.coe_mk]
  refine Subtype.ext ?_
  show (TuraevViro.UnknotExterior.torusPoint _).1.1 = _
  simp [TuraevViro.UnknotExterior.torusPoint, Knot.SphereTube.tube, Knot.SphereTube.coe_tubeMap,
    Knot.SphereTube.tubeFun]
  rw [show (Real.pi + 2 * Real.pi * (s : ℝ) : ℂ) = ((Real.pi + 2 * Real.pi * (s : ℝ) : ℝ) : ℂ) by
    push_cast; ring]
  generalize Real.pi + 2 * Real.pi * (s : ℝ) = φ
  ext i
  fin_cases i <;>
    simp [Knot.SphereTube.rho, Knot.SphereTube.twist, Complex.norm_exp_ofReal_mul_I,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, one_add_one_eq_two, div_eq_inv_mul]

/-- Non-example: on that exterior the loop run twice is no meridian loop. -/
theorem exists_not_isMeridianLoop :
    ∃ (T : TuraevViro.GluedTetrahedra ↥(Knot.SphereTube.tube 0).exterior) (L : T.CuspLoop),
      ¬(Knot.SphereTube.tube 0).IsMeridianLoop T L :=
  ⟨TuraevViro.UnknotExterior.triangulation, TuraevViro.UnknotExterior.meridian.twice,
    not_isMeridianLoop_twice ![false, true] (by decide)⟩

/-- A loop with a curl is no meridian loop, though the curve through the middles of its sides
winds once around the knot and not along it. -/
theorem exists_curl_not_isMeridianLoop :
    ∃ (T : TuraevViro.GluedTetrahedra ↥(Knot.SphereTube.tube 0).exterior) (L : T.CuspLoop)
      (x : ↥(Knot.SphereTube.tube 0).exterior) (γ : Path x x), L.IsRealization γ ∧
      (Knot.SphereTube.tube 0).IsMeridianPath (γ.map continuous_subtype_val) ∧
        ¬(Knot.SphereTube.tube 0).IsMeridianLoop T L := by
  obtain ⟨x, γ, hγ, a, b, ha, hb, hs⟩ := TuraevViro.UnknotExterior.exists_realization_curl
  exact ⟨_, _, x, γ, hγ, .inr ⟨a, b, ha, hb, hs⟩,
    fun ⟨_, γ', hγ', _⟩ => TuraevViro.UnknotExterior.not_isSimpleRealization_curl γ' hγ'⟩

end Knot.Tube.TriangulationDatumSanity

end
