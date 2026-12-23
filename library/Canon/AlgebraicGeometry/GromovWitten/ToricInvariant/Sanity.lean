/-
Tests for the equivariant invariants of toric Calabi-Yau threefolds.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.AlgebraicGeometry.GromovWitten.Localization.Sanity
import Canon.AlgebraicGeometry.GromovWitten.ToricThreefold.Sanity
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant
import Canon.Lemmas.GopakumarVafa.ConifoldInvariants
import Canon.Lemmas.FurtherNotions.FixedLocus.Line
import Canon.Lemmas.StatementNotions.GromovWitten.LineWeights
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Tests for the equivariant invariants of toric Calabi-Yau threefolds

* The weights at the fixed points, and finitely many graphs for a genus and a class.
* Integrals over the fixed maps of one graph: a line, its double covers, marked points.
* Integrals over all fixed maps, for any values of the parameters.
* The invariants are functions of the parameters with these integrals as values.  Values for the
  resolved conifold and local `ℙ²`, with and without marked points, and for constant maps.
-/

noncomputable section

namespace GromovWitten.ToricInvariantSanity

open Finset FurtherNotions ToricTriangulation

/-! ### The field and the weights -/

/-- The two parameters are algebraically independent over the rationals. -/
theorem injective_aeval_equivariantParameter :
    Function.Injective (MvPolynomial.aeval (R := ℚ) equivariantParameter) := by
  rw [show MvPolynomial.aeval equivariantParameter =
      IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) EquivariantField from
    MvPolynomial.algHom_ext fun i => by simp [equivariantParameter]]
  exact IsFractionRing.injective _ _

/-- Every element is a quotient of two polynomials in the parameters. -/
theorem exists_polynomial_quotient (x : EquivariantField) :
    ∃ p q : MvPolynomial (Fin 2) ℚ, MvPolynomial.aeval equivariantParameter q ≠ 0 ∧
      x = MvPolynomial.aeval equivariantParameter p /
        MvPolynomial.aeval equivariantParameter q := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 2) ℚ) x
  have e : MvPolynomial.aeval equivariantParameter =
      IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) EquivariantField :=
    MvPolynomial.algHom_ext fun i => by simp [equivariantParameter]
  refine ⟨p, q, ?_, by rw [e]; rfl⟩
  rw [e]
  exact fun h =>
    nonZeroDivisors.ne_zero hq (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))

/-- The weights at a fixed point add up to zero, the torus fixing the volume form. -/
theorem tangentWeight_sum (X : ToricTriangulation) (σ : Fin X.numTriangles) (i : Fin 3) :
    X.tangentWeight σ i + X.tangentWeight σ (i + 1) + X.tangentWeight σ (i + 2) = 0 := by
  have e : i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i := by revert i; decide
  simp only [tangentWeight, e.1, e.2, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

/-- The weights at the first fixed point of the resolved conifold: `s₂`, `-s₁ - s₂`, `s₁`. -/
theorem tangentWeight_resolvedConifold :
    resolvedConifold.tangentWeight ⟨0, Nat.two_pos⟩ 0 = equivariantParameter 1 ∧
      resolvedConifold.tangentWeight ⟨0, Nat.two_pos⟩ 1 =
        -equivariantParameter 0 - equivariantParameter 1 ∧
      resolvedConifold.tangentWeight ⟨0, Nat.two_pos⟩ 2 = equivariantParameter 0 := by
  simp [tangentWeight, resolvedConifold, conifoldVertex]
  ring

/-- The normal weights at the far end are `a - l t` for the near weight `a`, the degree `l` and
the tangent weight `t`. -/
theorem tangentWeight_normal (X : ToricTriangulation) (e : X.InteriorSide) :
    X.tangentWeight e.target.1 (e.target.2 + 2) =
      X.tangentWeight e.source.1 (e.source.2 + 1) -
        (e.normalDegree.1 : EquivariantField) * X.tangentWeight e.source.1 e.source.2 := by
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h1, h2⟩ := e
  have hσ := ToricThreefoldSanity.det_rotate X σ i
  have hτ := ToricThreefoldSanity.det_rotate X τ j
  have ei' : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  have ej' : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have ei := ei' i
  have ej := ej' j
  simp only [tangentWeight, InteriorSide.target, InteriorSide.source, InteriorSide.normalDegree,
    InteriorSide.framing, InteriorSide.start, InteriorSide.finish, apex, planeDet, ei, ej,
    Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul, Int.cast_one] at h1 h2 hσ hτ ⊢
  simp only [← h1, ← h2] at hτ ⊢
  have cσ := congrArg (fun z : ℤ => (z : EquivariantField)) hσ
  have cτ := congrArg (fun z : ℤ => (z : EquivariantField)) hτ
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_one] at cσ cτ
  linear_combination
    ((((X.vertex τ (j + 2)).1 : EquivariantField) - (X.vertex σ (i + 1)).1) *
        equivariantParameter 1 -
      (((X.vertex τ (j + 2)).2 : EquivariantField) - (X.vertex σ (i + 1)).2) *
        equivariantParameter 0) * cσ +
    ((((X.vertex σ (i + 2)).1 : EquivariantField) - (X.vertex σ i).1) * equivariantParameter 1 -
      (((X.vertex σ (i + 2)).2 : EquivariantField) - (X.vertex σ i).2) *
        equivariantParameter 0) * cτ

/-- The two ends of a curve have opposite weights, and no weight is zero. -/
theorem tangentWeight_ends (X : ToricTriangulation) (e : X.InteriorSide) :
    X.tangentWeight e.target.1 e.target.2 = -X.tangentWeight e.source.1 e.source.2 ∧
      X.tangentWeight e.source.1 e.source.2 ≠ 0 :=
  ⟨tangentWeight_target e, X.tangentWeight_ne_zero _ _⟩

/-- The weights of the three-torus at a fixed point are the basis dual to the rays `(p, 1)` of its
cone: the curve of a side has the weight one on the opposite ray, and zero on the two others. -/
theorem torusWeight_ray (X : ToricTriangulation) (σ : Fin X.numTriangles) (i j : Fin 3) :
    X.torusWeight ![((X.vertex σ j).1 : ℚ), (X.vertex σ j).2, 1] σ i =
      if j = i + 2 then 1 else 0 := by
  have h := congrArg (fun n : ℤ => (n : ℚ)) (X.det_eq_one σ)
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul, Int.cast_one] at h
  fin_cases i <;> fin_cases j <;> simp [torusWeight_eq, planeDet] <;> linarith

/-- The three-torus acts on the volume form with the third parameter. -/
theorem sum_torusWeight (X : ToricTriangulation) (u : Fin 3 → ℂ) (σ : Fin X.numTriangles) :
    ∑ i, X.torusWeight u σ i = u 2 := by
  have h := congrArg (fun n : ℤ => (n : ℂ)) (X.det_eq_one σ)
  simp only [planeDet, Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_mul, Int.cast_one] at h
  simp only [Fin.sum_univ_three, torusWeight_eq, planeDet, Prod.fst_sub, Prod.snd_sub, zero_add,
    show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
  push_cast
  linear_combination u 2 * h

/-- The torus that fixes the volume form has the parameters `(s₁, s₂, 0)` in the three-torus. -/
theorem torusWeight_eq_tangentWeight (X : ToricTriangulation) (σ : Fin X.numTriangles)
    (i : Fin 3) : X.torusWeight ![equivariantParameter 0, equivariantParameter 1, 0] σ i =
      X.tangentWeight σ i :=
  (X.map_tangentWeight (RingHom.id _) σ i).symm

/-- The two ends of a curve have opposite weights for the three-torus as well. -/
theorem torusWeight_target {X : ToricTriangulation} (u : Fin 3 → ℂ) (e : X.InteriorSide) :
    X.torusWeight u e.target.1 e.target.2 = -X.torusWeight u e.source.1 e.source.2 := by
  obtain ⟨⟨⟨σ, i⟩, ⟨τ, j⟩⟩, h1, h2⟩ := e
  simp only [torusWeight_eq, InteriorSide.target, InteriorSide.source, planeDet] at h1 h2 ⊢
  rw [h1, h2]
  push_cast [Prod.fst_sub, Prod.snd_sub]
  ring

/-! ### Graphs -/

/-- The degree of a graph on the divisor of a height bounds the number and degrees of edges. -/
theorem exists_bound (X : ToricTriangulation) :
    ∃ h : ℤ × ℤ → ℤ, ∀ Γ : X.LocalizationGraph,
      ∑ e, (Γ.degree e : ℤ) ≤ Finsupp.linearCombination ℤ h Γ.curveClass := by
  obtain ⟨h, hh⟩ := ToricThreefoldSanity.exists_degree_pos X
  refine ⟨h, fun Γ => ?_⟩
  rw [LocalizationGraph.curveClass, map_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [map_nsmul, nsmul_eq_mul]
  exact le_mul_of_one_le_right (Int.natCast_nonneg _) (hh _)

/-- Every vertex is an end of an edge, so there are at most twice as many vertices as edges. -/
theorem numVertices_le (X : ToricTriangulation) (Γ : X.LocalizationGraph) :
    Γ.numVertices ≤ Γ.numEdges * 2 := by
  have h : Function.Surjective fun p : Fin Γ.numEdges × Bool => Γ.endVertex p.1 p.2 := fun v => by
    obtain ⟨e, b, hb⟩ := Γ.exists_edge v
    exact ⟨(e, b), hb⟩
  simpa using Fintype.card_le_of_surjective _ h

/-- A connected graph has at most one vertex more than it has edges. -/
theorem numVertices_le_succ (X : ToricTriangulation) (Γ : X.LocalizationGraph) :
    Γ.numVertices ≤ Γ.numEdges + 1 := by
  obtain ⟨e₀⟩ : Nonempty (Fin Γ.numEdges) := ⟨⟨0, Γ.numEdges_pos⟩⟩
  let G := SimpleGraph.fromEdgeSet
    (Set.range fun e => s(Γ.endVertex e false, Γ.endVertex e true))
  have hr : ∀ v w, G.Reachable v w := fun v w => by
    induction Γ.connected v w with
    | rel a b h =>
      obtain ⟨e, rfl, rfl⟩ := h
      by_cases hab : Γ.endVertex e false = Γ.endVertex e true
      · rw [hab]
      · exact SimpleGraph.Adj.reachable ⟨⟨e, rfl⟩, hab⟩
    | refl a => exact SimpleGraph.Reachable.refl a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have : Nonempty (Fin Γ.numVertices) := ⟨Γ.endVertex e₀ false⟩
  have hG : G.Connected := ⟨hr⟩
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card G.edgeSet ≤ Γ.numEdges := by
    refine le_trans ?_ ((Set.ncard_image_le (f := fun e => s(Γ.endVertex e false,
      Γ.endVertex e true)) (s := Set.univ)).trans (by simp))
    rw [Nat.card_coe_set_eq, Set.image_univ]
    exact Set.ncard_le_ncard (by simp [G, SimpleGraph.edgeSet_fromEdgeSet])
  rw [Nat.card_fin] at h1
  omega

/-- Finitely many graphs have a given genus and class, so the invariant is a finite sum. -/
theorem finite_graphs (X : ToricTriangulation) (g : ℕ) (β : ℤ × ℤ →₀ ℤ) :
    Finite {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β} := by
  obtain ⟨h, hh⟩ := exists_bound X
  generalize hB : (Finsupp.linearCombination ℤ h β).toNat = B
  have bd : ∀ Γ : {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β},
      Γ.1.numEdges ≤ B ∧ (∀ e, Γ.1.degree e ≤ B) ∧ Γ.1.numVertices ≤ 2 * B ∧
        ∀ v, Γ.1.genus v ≤ g + 2 * B := by
    rintro ⟨Γ, hg, rfl⟩
    have h1 := hh Γ
    rw [← Nat.cast_sum] at h1
    have h2 : ∑ e, Γ.degree e ≤ B := by omega
    have h3 : Γ.numEdges ≤ ∑ e, Γ.degree e := by
      simpa using Finset.card_nsmul_le_sum Finset.univ Γ.degree 1 fun e _ => Γ.degree_pos e
    have h4 := numVertices_le X Γ
    refine ⟨by dsimp only; omega, fun e => ?_, by dsimp only; omega, fun v => ?_⟩
    · have := Finset.single_le_sum (fun e _ => Nat.zero_le (Γ.degree e)) (Finset.mem_univ e)
      dsimp only at *
      omega
    · have := Finset.single_le_sum (fun v _ => Nat.zero_le (Γ.genus v)) (Finset.mem_univ v)
      simp only [LocalizationGraph.totalGenus] at hg
      dsimp only at *
      omega
  let code : {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β} →
      Σ V : Fin (2 * B + 1), Σ E : Fin (B + 1), (Fin V → Fin X.numTriangles) ×
        (Fin V → Fin (g + 2 * B + 1)) × (Fin E → Bool → Fin V) × (Fin E → Bool → Fin 3) ×
          (Fin E → Fin (B + 1)) := fun Γ =>
    ⟨⟨Γ.1.numVertices, by have := (bd Γ).2.2.1; omega⟩,
      ⟨Γ.1.numEdges, by have := (bd Γ).1; omega⟩, Γ.1.place,
      fun v => ⟨Γ.1.genus v, by have := (bd Γ).2.2.2 v; omega⟩, Γ.1.endVertex, Γ.1.endAxis,
      fun e => ⟨Γ.1.degree e, by have := (bd Γ).2.1 e; omega⟩⟩
  refine Finite.of_injective code fun Γ Δ he => ?_
  obtain ⟨⟨V, E, pl, ge, ev, ea, de, _, _, _, _, _⟩, _⟩ := Γ
  obtain ⟨⟨V', E', pl', ge', ev', ea', de', _, _, _, _, _⟩, _⟩ := Δ
  simp only [code, Sigma.mk.inj_iff, Fin.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  rw [heq_eq_eq, Sigma.mk.inj_iff, Fin.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq, funext_iff, Fin.mk.injEq] at he
  obtain ⟨a, b, c, d, f⟩ := he
  obtain rfl : pl = pl' := funext a
  obtain rfl : ge = ge' := funext b
  obtain rfl : ev = ev' := funext fun e => funext (c e)
  obtain rfl : ea = ea' := funext fun e => funext (d e)
  obtain rfl : de = de' := funext f
  rfl

/-- A graph has a non-zero class, so the constant maps have to be counted apart. -/
theorem curveClass_ne_zero (X : ToricTriangulation) (Γ : X.LocalizationGraph) :
    Γ.curveClass ≠ 0 := by
  intro hc
  obtain ⟨h, hh⟩ := exists_bound X
  have h1 := hh Γ
  rw [hc, map_zero, ← Nat.cast_sum] at h1
  obtain ⟨e₀⟩ : Nonempty (Fin Γ.numEdges) := ⟨⟨0, Γ.numEdges_pos⟩⟩
  have h2 := Finset.single_le_sum (fun e _ => Nat.zero_le (Γ.degree e)) (Finset.mem_univ e₀)
  have := Γ.degree_pos e₀
  omega

/-- Two lines with the same two ends form a circle, of genus one. -/
theorem totalGenus_circle (X : ToricTriangulation) (Γ : X.LocalizationGraph)
    (hV : Γ.numVertices = 2) (hE : Γ.numEdges = 2) (hg : ∀ v, Γ.genus v = 0) :
    Γ.totalGenus = 1 := by
  simp [LocalizationGraph.totalGenus, hV, hE, hg]

/-- Two double covers of the curve of the resolved conifold have four times its class. -/
theorem curveClass_double_covers (Γ : resolvedConifold.LocalizationGraph) (hE : Γ.numEdges = 2)
    (hd : ∀ e, Γ.degree e = 2) : Γ.curveClass = conifoldClass 4 := by
  rw [LocalizationGraph.curveClass]
  simp only [hd, GopakumarVafa.curveClass_conifold, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, hE, ← mul_smul]
  rfl

/-- The covers of degree `d` of an interior side, the first end over its source and numbered `v`. -/
abbrev lineGraph {X : ToricTriangulation} (e : X.InteriorSide) (v : Fin 2) (d : ℕ := 1)
    (hd : 0 < d := by exact Nat.one_pos) : X.LocalizationGraph where
  numVertices := 2
  numEdges := 1
  place i := if i = v then e.source.1 else e.target.1
  genus _ := 0
  endVertex _ b := if b then v + 1 else v
  endAxis _ b := if b then e.target.2 else e.source.2
  degree _ := d
  degree_pos _ := hd
  adjacent _ := by
    have h : v + 1 ≠ v := (show ∀ w : Fin 2, w + 1 ≠ w by decide) v
    simp only [Bool.false_eq_true, if_false, if_true, if_neg h]
    exact e.2
  connected a b := by
    have h : ∀ c : Fin 2, c = v ∨ c = v + 1 := fun c =>
      (show ∀ v c : Fin 2, c = v ∨ c = v + 1 by decide) v c
    have hv : Relation.EqvGen (fun x y => ∃ _ : Fin 1, (if false = true then v + 1 else v) = x ∧
        (if true = true then v + 1 else v) = y) v (v + 1) :=
      Relation.EqvGen.rel _ _ ⟨0, by simp, by simp⟩
    rcases h a with rfl | rfl <;> rcases h b with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact hv
    · exact Relation.EqvGen.symm _ _ hv
    · exact Relation.EqvGen.refl _
  exists_edge c := (show ∀ v c : Fin 2, ∃ (_ : Fin 1) (b : Bool),
    (if b then v + 1 else v) = c by decide) v c
  numEdges_pos := Nat.one_pos

section Lines

variable {X : ToricTriangulation} (e : X.InteriorSide) (v : Fin 2)

/-- The edge of a line graph is the side itself. -/
theorem side_lineGraph {d : ℕ} (hd : 0 < d) (i : Fin 1) : (lineGraph e v d hd).side i = e := by
  have h : v + 1 ≠ v := (show ∀ w : Fin 2, w + 1 ≠ w by decide) v
  refine Subtype.ext ?_
  simp [LocalizationGraph.side, h, InteriorSide.source, InteriorSide.target]

/-- The class of a line graph. -/
theorem curveClass_lineGraph {d : ℕ} (hd : 0 < d) :
    (lineGraph e v d hd).curveClass = d • ToricTriangulation.curveClass e := by
  rw [LocalizationGraph.curveClass, Fin.sum_univ_one, side_lineGraph]

variable {e v} in
/-- Different sides and numberings give different graphs. -/
theorem lineGraph_injective {e' : X.InteriorSide} {v' : Fin 2}
    (h : lineGraph e v = lineGraph e' v') : e = e' ∧ v = v' := by
  simp only [lineGraph, LocalizationGraph.mk.injEq, heq_eq_eq, funext_iff] at h
  obtain ⟨-, -, hp, -, hev, hax, -⟩ := h
  obtain rfl : v = v' := by simpa using hev 0 false
  have hne : v + 1 ≠ v := (show ∀ w : Fin 2, w + 1 ≠ w by decide) v
  refine ⟨Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)), rfl⟩
  · simpa [InteriorSide.source] using hp v
  · simpa [InteriorSide.source] using hax 0 false
  · simpa [InteriorSide.target, hne] using hp (v + 1)
  · simpa [InteriorSide.target] using hax 0 true

/-- Every invariant curve carries the graph of one edge. -/
theorem exists_oneEdge (X : ToricTriangulation) (e : X.InteriorSide) :
    ∃ Γ : X.LocalizationGraph, Γ.numEdges = 1 ∧ Γ.totalGenus = 0 ∧
      Γ.curveClass = curveClass e :=
  ⟨lineGraph e 0, rfl, rfl, (curveClass_lineGraph e 0 one_pos).trans (one_nsmul _)⟩

/-- Graphs may have loops: two lines over one invariant curve, with the same two ends, form a circle
of genus one. -/
theorem exists_circle (X : ToricTriangulation) (e : X.InteriorSide) :
    ∃ Γ : X.LocalizationGraph, (∀ v, Γ.genus v = 0) ∧ Γ.totalGenus = 1 ∧
      Γ.curveClass = 2 • curveClass e := by
  let Γ : X.LocalizationGraph :=
    { lineGraph e 0 with
      numEdges := 2
      endVertex := fun _ => (lineGraph e 0).endVertex 0
      endAxis := fun _ => (lineGraph e 0).endAxis 0
      degree := fun _ => 1
      degree_pos := fun _ => one_pos
      adjacent := fun _ => (lineGraph e 0).adjacent 0
      connected := fun v w => ((lineGraph e 0).connected v w).mono fun _ _ ⟨_, h⟩ => ⟨0, h⟩
      exists_edge := fun v => let ⟨_, b, h⟩ := (lineGraph e 0).exists_edge v; ⟨0, b, h⟩
      numEdges_pos := two_pos }
  have h (i : Fin 2) : Γ.side i = e := side_lineGraph e 0 one_pos 0
  refine ⟨Γ, fun _ => rfl, rfl, (Fin.sum_univ_two _).trans ?_⟩
  rw [h, h, two_nsmul]
  exact congrArg₂ (· + ·) (one_nsmul _) (one_nsmul _)

/-- A graph of genus zero with one edge is the graph of a cover of an invariant curve. -/
theorem exists_eq_lineGraph (Γ : X.LocalizationGraph) (hg : Γ.totalGenus = 0)
    (hE : Γ.numEdges = 1) : ∃ e v d hd, Γ = lineGraph e v d hd := by
  obtain ⟨V, E, pl, ge, ev, ea, de, hd, hadj, hcon, hex, hpos⟩ := Γ
  obtain rfl : E = 1 := hE
  simp only [LocalizationGraph.totalGenus] at hg
  let e₀ : X.InteriorSide :=
    ⟨((pl (ev 0 false), ea 0 false), (pl (ev 0 true), ea 0 true)), hadj 0⟩
  have hne : ev 0 false ≠ ev 0 true := fun h =>
    ToricThreefoldSanity.source_ne_target _ e₀ (congrArg pl h)
  have h1 : Function.Surjective fun b => ev 0 b := fun v => by
    obtain ⟨e, b, hb⟩ := hex v
    exact ⟨b, by rw [← hb, Subsingleton.elim (0 : Fin 1) e]⟩
  have h2 : Function.Injective fun b => ev 0 b := fun a b h => by
    cases a <;> cases b <;> simp_all [eq_comm]
  obtain rfl : V = 2 := by simpa using (Fintype.card_of_bijective ⟨h2, h1⟩).symm
  refine ⟨e₀, ev 0 false, de 0, hd 0, ?_⟩
  have hge : ge = fun _ => 0 := funext fun v => by
    have := Finset.single_le_sum (fun v _ => Nat.zero_le (ge v)) (Finset.mem_univ v)
    omega
  have hde : de = fun _ => de 0 := funext fun e => congrArg de (Subsingleton.elim e 0)
  have other : ∀ a b : Fin 2, a ≠ b → b = a + 1 := by decide
  have hev : ev = fun _ b => if b = true then ev 0 false + 1 else ev 0 false :=
    funext fun e => funext fun b => by
      rw [Subsingleton.elim e 0]
      cases b
      · rfl
      · exact other _ _ hne
  have hea : ea = fun _ b => if b = true then ea 0 true else ea 0 false :=
    funext fun e => funext fun b => by rw [Subsingleton.elim e 0]; cases b <;> rfl
  have hpl : pl = fun i => if i = ev 0 false then pl (ev 0 false) else pl (ev 0 true) :=
    funext fun i => by
      split_ifs with hi
      · rw [hi]
      · rw [(other _ _ (Ne.symm hi)).trans (other _ _ hne).symm]
  simp only [lineGraph, e₀, InteriorSide.source, InteriorSide.target]
  congr 1

variable (p : ℤ × ℤ) (hp : ∀ e : X.InteriorSide, ToricTriangulation.curveClass e p = 1)
include hp

/-- If a divisor meets every curve once, a graph of genus zero of degree one on it is a single
line. -/
theorem eq_lineGraph_of_degree_one (Γ : X.LocalizationGraph) (hg : Γ.totalGenus = 0)
    (hc : Γ.curveClass p = 1) : ∃ e v, Γ = lineGraph e v := by
  have hsum : ∑ e, Γ.degree e = 1 := by
    rw [LocalizationGraph.curveClass, Finsupp.finsetSum_apply] at hc
    have e1 : ∀ e, (Γ.degree e • ToricTriangulation.curveClass (Γ.side e)) p =
        (Γ.degree e : ℤ) := fun e => by
      rw [Finsupp.smul_apply, nsmul_eq_mul, hp, mul_one]
    rw [Finset.sum_congr rfl fun e _ => e1 e, ← Nat.cast_sum] at hc
    exact_mod_cast hc
  have hE : Γ.numEdges ≤ ∑ e, Γ.degree e := by
    simpa using Finset.card_nsmul_le_sum Finset.univ Γ.degree 1 fun e _ => Γ.degree_pos e
  have := Γ.numEdges_pos
  obtain ⟨e, v, d, hd, rfl⟩ := exists_eq_lineGraph Γ hg (by omega)
  obtain rfl : d = 1 := by simpa using hsum
  exact ⟨e, v, rfl⟩

/-- A sum over the graphs of genus zero and degree one is one over the oriented curves, in two
numberings. -/
theorem finsum_lineGraph [Fintype X.InteriorSide] {β : ℤ × ℤ →₀ ℤ}
    (hβ : ∀ e : X.InteriorSide, ToricTriangulation.curveClass e = β) {M : Type*} [AddCommMonoid M]
    (F : X.LocalizationGraph → M) :
    ∑ᶠ Γ : {Γ : X.LocalizationGraph // Γ.totalGenus = 0 ∧ Γ.curveClass = β}, F Γ.1 =
      ∑ x : X.InteriorSide × Fin 2, F (lineGraph x.1 x.2) := by
  let f : X.InteriorSide × Fin 2 → {Γ : X.LocalizationGraph //
      Γ.totalGenus = 0 ∧ Γ.curveClass = β} := fun x =>
    ⟨lineGraph x.1 x.2, rfl, (curveClass_lineGraph _ _ one_pos).trans
      ((one_nsmul _).trans (hβ _))⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => ?_, fun Γ => ?_⟩
    · obtain ⟨h1, h2⟩ := lineGraph_injective (congrArg Subtype.val h)
      exact Prod.ext h1 h2
    · have hc : Γ.1.curveClass p = 1 := by
        obtain ⟨e⟩ : Nonempty (Fin Γ.1.numEdges) := ⟨⟨0, Γ.1.numEdges_pos⟩⟩
        rw [Γ.2.2, ← hβ (Γ.1.side e), hp]
      obtain ⟨e, v, h⟩ := eq_lineGraph_of_degree_one p hp Γ.1 Γ.2.1 hc
      exact ⟨(e, v), Subtype.ext h.symm⟩
  rw [← finsum_eq_of_bijective f hf (fun _ => rfl), finsum_eq_sum_of_fintype]

end Lines

/-! ### The fixed maps of one graph -/

/-- The contribution of an edge: the class of the cover, divided by the number `d` of its deck
transformations. -/
def FixedLocus.edgeClass {K : Type*} [Field K] {r : ℕ} (t : K) (a : Fin r → K) (l : Fin r → ℤ)
    (d : ℕ) : K :=
  coverClass t a l d / (d : K)

/-- The contribution of an edge is compatible with maps of fields. -/
theorem FixedLocus.map_edgeClass {K L : Type*} [Field K] [Field L] (φ : K →+* L) {r : ℕ} (t : K)
    (a : Fin r → K) (l : Fin r → ℤ) (d : ℕ) :
    φ (FixedLocus.edgeClass t a l d) = FixedLocus.edgeClass (φ t) (fun i => φ (a i)) l d := by
  simp only [FixedLocus.edgeClass, map_div₀, map_natCast, FixedLocus.map_coverClass]

/-- The contribution of an edge is the one in the localization formula. -/
theorem FixedLocus.edgeClass_eq_edgeContribution {K : Type*} [Field K] [Algebra ℚ K]
    {a : Fin 3 → K} (ha : a 0 ≠ 0) {l : Fin 3 → ℤ} (hl : l 0 = 2) {d : ℕ} (hd : d ≠ 0)
    (h : ∀ i : Fin 3, i ≠ 0 → ∀ k ∈ Finset.Icc (0 : ℤ) (l i * (d : ℤ)),
      a i - (k : K) * (a 0 / (d : K)) ≠ 0) :
    FixedLocus.edgeClass (a 0) a l d = edgeContribution (a 0) (a 1) (a 2) (l 1) (l 2) d := by
  have hd' : (d : K) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ K) d]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hd)
  rw [FixedLocus.edgeClass, coverClass_eq_edgeContribution ha hl hd h, mul_div_cancel_left₀ _ hd']

/-- The contribution of an isomorphism to a curve with the normal degrees `-1`. -/
theorem FixedLocus.edgeClass_one {K : Type*} [Field K] [Algebra ℚ K] {t : K} (ht : t ≠ 0)
    {u : Fin 3 → K} (hu : u 0 = t) :
    FixedLocus.edgeClass t u ![2, -1, -1] 1 = -(t ^ 2)⁻¹ := by
  rw [FixedLocus.edgeClass, coverClass_one ht hu, Nat.cast_one, div_one]

/-- The contribution of a double cover of a curve with the normal degrees `-1`. -/
theorem FixedLocus.edgeClass_two {K : Type*} [Field K] [Algebra ℚ K] {t : K} (ht : t ≠ 0)
    {u : Fin 3 → K} (hu : u 0 = t) :
    FixedLocus.edgeClass t u ![2, -1, -1] 2 =
      (2 * u 1 + t) * (2 * u 2 + t) / (2 * t ^ 4) := by
  rw [FixedLocus.edgeClass, coverClass_two ht hu, div_div, Nat.cast_ofNat, mul_comm (t ^ 4)]

section Covers

variable {X : ToricTriangulation}

/-- **The covers of an invariant curve** with the exponents `a` of the marked points at its ends. -/
theorem fixedIntegral_lineGraph (e : X.InteriorSide) (v : Fin 2) {d : ℕ} (hd : 0 < d)
    {w : Fin X.numTriangles → Fin 3 → ℂ} {t u : ℂ} (ht : t ≠ 0) (hu : u ≠ 0)
    (hs : w e.source.1 e.source.2 = t) (he : w e.target.1 e.target.2 = u) (a : Fin 2 → List ℕ) :
    (lineGraph e v d hd).fixedIntegral w a =
      FixedLocus.edgeClass t (fun i => w e.source.1 (e.source.2 + i))
        ![2, e.normalDegree.1, e.normalDegree.2] d *
      (markedVertexContribution 0 (w e.source.1) ![t / d] (a v) *
        markedVertexContribution 0 (w e.target.1) ![u / d] (a (v + 1))) / 4 := by
  subst hs he
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h : v + 1 ≠ v := (show ∀ w : Fin 2, w + 1 ≠ w by decide) v
  have hf : ∀ c : Fin 2, (lineGraph e v d hd).flags c = [((0 : Fin 1), decide (c ≠ v))] := fun c =>
    (show ∀ v c : Fin 2, (((List.finRange 1).flatMap fun e => [(e, false), (e, true)]).filter
      fun h => (if h.2 = true then v + 1 else v) = c) = [((0 : Fin 1), decide (c ≠ v))] by
        decide) v c
  have hv (F : Fin 2 → ℂ) : F 0 * F 1 = F v * F (v + 1) := by
    rcases (show ∀ w : Fin 2, w = 0 ∨ w = 1 by decide) v with rfl | rfl
    exacts [rfl, mul_comm _ _]
  refine (congrArg (· / _) (FixedLocus.integral_line _ (x := fun i =>
    (if i = v then w e.source.1 e.source.2 else w e.target.1 e.target.2) / d) (fun i => ?_)
    (fun i => ?_) _)).trans ?_
  · split_ifs <;> exact div_ne_zero ‹_› hd'
  · refine (congrArg (List.map _) (hf i)).trans ?_
    by_cases h : i = v <;> simp [h]
  · rw [hv fun i => markedVertexContribution 0 (w ((lineGraph e v d hd).place i))
      ![(if i = v then w e.source.1 e.source.2 else w e.target.1 e.target.2) / d] (a i)]
    simp only [Finset.univ_unique, Finset.prod_singleton, side_lineGraph, if_true, if_neg h]
    rw [FixedLocus.edgeClass, ← coverClass_sub _ (w e.source.1) _ _ e.source.2]
    norm_num [Nat.factorial, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring

/-- Both normal degrees of the zero section of the resolved conifold are `-1`. -/
theorem normalDegree_conifold (e : resolvedConifold.InteriorSide) : e.normalDegree = (-1, -1) := by
  rcases GopakumarVafa.interiorSide_eq_or e with rfl | rfl <;> decide

/-- The graphs of the covers of the zero section of the resolved conifold. -/
theorem exists_eq_lineGraph_conifold {Γ : resolvedConifold.LocalizationGraph}
    (hg : Γ.totalGenus = 0) (hE : Γ.numEdges = 1) {d : ℕ} (hc : Γ.curveClass = conifoldClass d) :
    ∃ e v hd, Γ = lineGraph e v d hd := by
  obtain ⟨e, v, d', hd, rfl⟩ := exists_eq_lineGraph Γ hg hE
  rw [curveClass_lineGraph, GopakumarVafa.curveClass_conifold] at hc
  obtain rfl := GopakumarVafa.conifoldClass_injective hc
  exact ⟨e, v, hd, rfl⟩

section Conifold

variable {w : Fin resolvedConifold.numTriangles → Fin 3 → ℂ} {t : ℂ} (ht : t ≠ 0)
  (h0 : w ⟨0, Nat.two_pos⟩ 1 = t) (h1 : w ⟨1, Nat.one_lt_two⟩ 1 = -t)
include ht h0 h1

/-- The isomorphisms from a line to the zero section of the resolved conifold. -/
theorem fixedIntegral_lineGraph_conifold (e : resolvedConifold.InteriorSide) (v : Fin 2)
    (a : Fin 2 → List ℕ) :
    (lineGraph e v).fixedIntegral w a = -(t ^ 2)⁻¹ *
      (markedVertexContribution 0 (w e.source.1) ![w e.source.1 1] (a v) *
        markedVertexContribution 0 (w e.target.1) ![w e.target.1 1] (a (v + 1))) / 4 := by
  have hw : e.source.2 = 1 ∧ e.target.2 = 1 ∧ w e.source.1 1 ≠ 0 ∧ w e.target.1 1 ≠ 0 ∧
      w e.source.1 1 ^ 2 = t ^ 2 := by
    rcases GopakumarVafa.interiorSide_eq_or e with rfl | rfl
    · exact ⟨rfl, rfl, h0 ▸ ht, h1 ▸ neg_ne_zero.2 ht, congrArg (· ^ 2) h0⟩
    · exact ⟨rfl, rfl, h1 ▸ neg_ne_zero.2 ht, h0 ▸ ht, (congrArg (· ^ 2) h1).trans (neg_sq t)⟩
  obtain ⟨hs, ht', hs0, ht0, h2⟩ := hw
  rw [fixedIntegral_lineGraph _ _ one_pos (hs ▸ hs0) (ht' ▸ ht0) rfl rfl, normalDegree_conifold,
    FixedLocus.edgeClass_one (hs ▸ hs0) (by rw [add_zero]), hs, ht', h2]
  simp

/-- **A marked point at one end of the zero section** of the resolved conifold, whatever the weights
of the normal bundle: the cotangent line there has the opposite weight. -/
theorem fixedIntegral_marked_line (Γ : resolvedConifold.LocalizationGraph)
    (hg : Γ.totalGenus = 0) (hc : Γ.curveClass = conifoldClass 1) (v : Fin Γ.numVertices) (k : ℕ) :
    Γ.fixedIntegral w (fun u => if u = v then [k] else []) =
      (-w (Γ.place v) 1) ^ k / (4 * w (Γ.place v) 1) := by
  obtain ⟨e, u, hd, rfl⟩ :=
    exists_eq_lineGraph_conifold hg (StatementNotions.GromovWitten.numEdges_eq_one hc) hc
  have hw : w e.source.1 1 = t ∧ w e.target.1 1 = -t ∨
      w e.source.1 1 = -t ∧ w e.target.1 1 = t := by
    rcases GopakumarVafa.interiorSide_eq_or e with rfl | rfl
    exacts [.inl ⟨h0, h1⟩, .inr ⟨h1, h0⟩]
  rw [fixedIntegral_lineGraph_conifold ht h0 h1]
  have hne : u + 1 ≠ u := (show ∀ w : Fin 2, w + 1 ≠ w by decide) u
  have hm (w : Fin 3 → ℂ) (z : ℂ) : markedVertexContribution 0 w ![z] ([k] : List ℕ) = (-z) ^ k :=
    LocalizationSanity.markedVertex_end w z k
  have hm0 (w : Fin 3 → ℂ) (z : ℂ) : markedVertexContribution 0 w ![z] ([] : List ℕ) = z :=
    vertex_zero_one w _
  rcases (show ∀ v u : Fin 2, v = u ∨ v = u + 1 by decide) v u with hv | hv
  · simp only [hv, if_true, hne, if_false, hm, hm0]
    rcases hw with ⟨hs, ht'⟩ | ⟨hs, ht'⟩ <;> rw [hs, ht'] <;> field_simp
  · simp only [hv, if_true, hne.symm, hne, if_false, hm, hm0]
    rcases hw with ⟨hs, ht'⟩ | ⟨hs, ht'⟩ <;> rw [hs, ht'] <;> field_simp

/-- **The zero section counts once**: a quarter for each of the four numberings of its graph. -/
theorem fixedIntegral_line (Γ : resolvedConifold.LocalizationGraph) (hg : Γ.totalGenus = 0)
    (hc : Γ.curveClass = conifoldClass 1) : Γ.fixedIntegral w (fun _ => []) = 1 / 4 := by
  obtain ⟨e, u, hd, rfl⟩ :=
    exists_eq_lineGraph_conifold hg (StatementNotions.GromovWitten.numEdges_eq_one hc) hc
  have hw : w e.source.1 1 * w e.target.1 1 = -t ^ 2 := by
    rcases GopakumarVafa.interiorSide_eq_or e with rfl | rfl
    · exact (congrArg₂ _ h0 h1).trans (by ring)
    · exact (congrArg₂ _ h1 h0).trans (by ring)
  rw [fixedIntegral_lineGraph_conifold ht h0 h1, Multiset.coe_nil, vertex_zero_one, vertex_zero_one]
  simp only [Matrix.cons_val_zero, hw]
  field_simp

end Conifold

/-- **Double covers of the zero section** of the resolved conifold without contracted curves. -/
theorem fixedIntegral_double_cover {w : Fin resolvedConifold.numTriangles → Fin 3 → ℂ} {t a : ℂ}
    (ht : t ≠ 0) (h0 : w ⟨0, Nat.two_pos⟩ = ![-t - a, t, a])
    (h1 : w ⟨1, Nat.one_lt_two⟩ = ![a + t, -t, -a]) (Γ : resolvedConifold.LocalizationGraph)
    (hE : Γ.numEdges = 1) (hg : Γ.totalGenus = 0) (hc : Γ.curveClass = conifoldClass 2) :
    Γ.fixedIntegral w (fun _ => []) = (2 * a + t) ^ 2 / (32 * t ^ 2) := by
  obtain ⟨e, v, hd, rfl⟩ := exists_eq_lineGraph_conifold hg hE hc
  obtain ⟨s, x, y, hs, hu, ht', e1, e2⟩ : ∃ s x y : ℂ, s ≠ 0 ∧
      (fun i => w e.source.1 (e.source.2 + i)) = ![s, x, y] ∧ w e.target.1 e.target.2 = -s ∧
        s ^ 2 = t ^ 2 ∧ (2 * x + s) * (2 * y + s) = -(2 * a + t) ^ 2 := by
    rcases GopakumarVafa.interiorSide_eq_or e with rfl | rfl
    · refine ⟨t, a, -t - a, ht, ?_, congrFun h1 1, rfl, by ring⟩
      exact funext fun i => (congrFun h0 (1 + i)).trans (by fin_cases i <;> rfl)
    · refine ⟨-t, -a, a + t, neg_ne_zero.2 ht, ?_, (congrFun h0 1).trans (neg_neg t).symm,
        neg_sq t, by ring⟩
      exact funext fun i => (congrFun h1 (1 + i)).trans (by fin_cases i <;> rfl)
  have hs' : w e.source.1 e.source.2 = s := by simpa using congrFun hu 0
  rw [fixedIntegral_lineGraph _ _ _ hs (neg_ne_zero.2 hs) hs' ht', normalDegree_conifold,
    Multiset.coe_nil, vertex_zero_one, vertex_zero_one, hu, FixedLocus.edgeClass_two hs rfl,
    show (2 * ![s, x, y] 1 + s) * (2 * ![s, x, y] 2 + s) = _ from e2, ← e1]
  simp
  field_simp
  ring

/-- **Double covers of a curve with the normal degrees `1` and `-3`**, such as a line in the plane
of local `ℙ²`, where the torus has the weights `t`, `a`, `-t - a` at the first end. -/
theorem fixedIntegral_plane_double_cover {X : ToricTriangulation}
    {w : Fin X.numTriangles → Fin 3 → ℂ} {t a : ℂ} (ht : t ≠ 0) (ha : a ≠ 0) (h1 : a ≠ t)
    (h2 : 2 * a ≠ t) (Γ : X.LocalizationGraph) (hE : Γ.numEdges = 1) (hg : Γ.totalGenus = 0)
    (hd : ∀ i, Γ.degree i = 2) (hn : ∀ i, (Γ.side i).normalDegree = (1, -3))
    (hs : ∀ i j, w (Γ.side i).source.1 ((Γ.side i).source.2 + j) = ![t, a, -t - a] j)
    (hw : ∀ i, w (Γ.side i).target.1 (Γ.side i).target.2 = -t) :
    Γ.fixedIntegral w (fun _ => []) = (2 * a + t) * (2 * a - 3 * t) / (32 * t ^ 2) := by
  have hb : FixedLocus.edgeClass t ![t, a, -t - a] ![2, 1, -3] 2 =
      -(2 * a + t) * (2 * a - 3 * t) / (2 * t ^ 4) := by
    refine (FixedLocus.edgeClass_eq_edgeContribution (K := ℂ) (a := ![t, a, -t - a])
      (l := ![2, 1, -3]) ht rfl two_ne_zero fun i hi k hk => ?_).trans ?_
    · fin_cases i
      · exact (hi rfl).elim
      · have : k = 0 ∨ k = 1 ∨ k = 2 := by
          have := Finset.mem_Icc.1 hk
          simp at this
          omega
        rcases this with rfl | rfl | rfl
        · simpa using ha
        · exact fun h => h2 (by simp at h; linear_combination 2 * h)
        · exact fun h => h1 (by simp at h; linear_combination h)
      · have := Finset.mem_Icc.1 hk
        simp at this
        omega
    · exact LocalizationSanity.edge_plane_two t a ha (sub_ne_zero.2 h1) (sub_ne_zero.2 h2)
  obtain ⟨e, v, d, hd', rfl⟩ := exists_eq_lineGraph Γ hg hE
  obtain rfl : d = 2 := hd 0
  have hn := hn 0
  have hs := hs 0
  have hw := hw 0
  rw [side_lineGraph] at hn hs hw
  have hs0 : w e.source.1 e.source.2 = t := by simpa using hs 0
  rw [fixedIntegral_lineGraph _ _ _ ht (neg_ne_zero.2 ht) hs0 hw, hn,
    Multiset.coe_nil, vertex_zero_one, vertex_zero_one, show
      (fun i => w e.source.1 (e.source.2 + i)) = ![t, a, -t - a] from funext hs, hb]
  simp
  field_simp
  ring

end Covers

/-! ### All fixed maps, for any values of the parameters -/

section FixedIntegral

variable {X : ToricTriangulation} (u : Fin 3 → ℂ) {n : ℕ}

/-- There are no maps outside the monoid of the invariant curves. -/
theorem fixedIntegral_eq_zero (g : ℕ) {β : ℤ × ℤ →₀ ℤ} (hβ : β ∉ X.invariantCurveMonoid)
    (a : Fin n → ℕ) (γ : Fin n → Fin X.numTriangles → ℂ) : X.fixedIntegral u g β a γ = 0 := by
  rw [fixedIntegral, if_neg fun h : β = 0 => hβ (h ▸ zero_mem _)]
  refine finsum_eq_zero_of_forall_eq_zero ?_
  rintro ⟨Γ, _, rfl⟩
  refine absurd ?_ hβ
  rw [LocalizationGraph.curveClass]
  exact AddSubmonoid.sum_mem _ fun e _ =>
    AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self (Γ.side e))) _

/-- Constant maps with the insertions restricted to their images. -/
theorem fixedIntegral_constant (g : ℕ) (a : Fin n → ℕ) (γ : Fin n → Fin X.numTriangles → ℂ) :
    X.fixedIntegral u g 0 a γ = ∑ σ, (∏ j, γ j σ) * markedVertexContribution g
      (X.torusWeight u σ) (fun j : Fin 0 => j.elim0) (Finset.univ.val.map a) := by
  rw [fixedIntegral, if_pos rfl]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [FixedLocus.integral_constant, Fin.univ_val_map]
  exact congrArg (fun z : Fin 0 → ℂ => _ * markedVertexContribution g _ z _) (Subsingleton.elim _ _)

/-- **The triple product of the constant maps** is Bott's residue sum. -/
theorem fixedIntegral_triple (γ : Fin 3 → Fin X.numTriangles → ℂ) :
    X.fixedIntegral u 0 0 ![0, 0, 0] γ =
      ∑ σ, (γ 0 σ * γ 1 σ * γ 2 σ) / ∏ i, X.torusWeight u σ i := by
  rw [fixedIntegral, if_pos rfl]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [FixedLocus.integral_constant_three, if_pos (by decide), Fin.prod_univ_three, div_eq_mul_inv]

/-- A cotangent line class vanishes on the rational curves with three special points. -/
theorem fixedIntegral_psi_three (γ : Fin 3 → Fin X.numTriangles → ℂ) :
    X.fixedIntegral u 0 0 ![1, 0, 0] γ = 0 := by
  rw [fixedIntegral, if_pos rfl]
  refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
  rw [FixedLocus.integral_constant_three, if_neg (by decide)]

/-- There are no constant maps where no curve is stable. -/
theorem fixedIntegral_unstable {g : ℕ} (h : 2 * g + n ≤ 2) (a : Fin n → ℕ)
    (γ : Fin n → Fin X.numTriangles → ℂ) : X.fixedIntegral u g 0 a γ = 0 := by
  rw [fixedIntegral_constant]
  refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
  by_cases h0 : Finset.univ.val.map a = 0
  · rw [h0, vertex_eq_sum g _ _ fun _ => ⟨by simp, by simp⟩]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_)
    exact hodgeIntegral_of_le_two (by simp; omega) _
  · rw [markedVertexContribution, if_neg h0, if_neg (by simp)]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_)
    exact hodgeIntegral_of_le_two (by simp; omega) _

/-- **Constant maps of elliptic curves** with one marked point: a class is integrated against
`-c₂ / 24`, and with `ψ` against the Euler class over `24`. -/
theorem fixedIntegral_elliptic (hu : ∀ σ i, X.torusWeight u σ i ≠ 0) (γ : Fin X.numTriangles → ℂ) :
    X.fixedIntegral u 1 0 ![0] ![γ] = -∑ σ, γ σ * (∑ i, (X.torusWeight u σ i)⁻¹) / 24 ∧
      X.fixedIntegral u 1 0 ![1] ![γ] = ∑ σ, γ σ / 24 := by
  have h : psiNumber 1 {0} = 0 ∧ hodgeCharNumber 1 {0} {0} = 1 / 24 := by decide +kernel
  rw [fixedIntegral_constant, fixedIntegral_constant, ← Finset.sum_neg_distrib]
  refine ⟨Finset.sum_congr rfl fun σ _ => ?_, Finset.sum_congr rfl fun σ _ => ?_⟩ <;>
    rw [Fin.prod_univ_one]
  · rw [show (Finset.univ.val.map ![0] : Multiset ℕ) = {0} from rfl, markedVertexContribution,
      if_neg (by simp), if_neg (by simp)]
    have h0 := hu σ 0
    have h1 := hu σ 1
    have h2 := hu σ 2
    simp only [hodgeIntegral_one_prod_dual]
    simp [h, Fin.prod_univ_three, Fin.sum_univ_three]
    field_simp
    ring
  · rw [show (Finset.univ.val.map ![1] : Multiset ℕ) = {1} from rfl,
      LocalizationSanity.markedVertex_elliptic (hu σ)]
    simp [div_eq_mul_inv]

end FixedIntegral

/-! ### The zero section of the resolved conifold -/

section ZeroSection

/-- The factor of an end of the zero section with the exponents `s` of its marked points. -/
abbrev endFactor {K : Type*} [Field K] [Algebra ℚ K] (u : Fin 3 → K) (s : Multiset ℕ) : K :=
  markedVertexContribution 0 u ![u 1] s

/-- The marked points on the zero section lie at its two ends, summed over the ends. -/
abbrev lineSum {K : Type*} [Field K] [Algebra ℚ K]
    (w : Fin resolvedConifold.numTriangles → Fin 3 → K) {n : ℕ} (a : Fin n → ℕ)
    (γ : Fin n → Fin resolvedConifold.numTriangles → K) : K :=
  ∑ q : Fin n → Bool, (∏ j, γ j (if q j then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.two_pos⟩)) *
    endFactor (w ⟨0, Nat.two_pos⟩) ((univ.filter fun j => q j = false).val.map a) *
    endFactor (w ⟨1, Nat.one_lt_two⟩) ((univ.filter fun j => q j = true).val.map a)

/-- The zero section meets the divisor of the vertex `(0, 0)` once. -/
theorem curveClass_origin (e : resolvedConifold.InteriorSide) :
    ToricTriangulation.curveClass e (0, 0) = 1 := by
  rw [GopakumarVafa.curveClass_conifold]
  exact ToricThreefoldSanity.conifold_curveClass.1

variable {w : Fin resolvedConifold.numTriangles → Fin 3 → ℂ} {t : ℂ} (ht : t ≠ 0)
  (h0 : w ⟨0, Nat.two_pos⟩ 1 = t) (h1 : w ⟨1, Nat.one_lt_two⟩ 1 = -t)
include ht h0 h1

/-- One graph of the zero section with marked points on its vertices in every way. -/
theorem sum_lineGraph_conifold (e : resolvedConifold.InteriorSide) (v : Fin 2) {n : ℕ}
    (a : Fin n → ℕ) (γ : Fin n → Fin resolvedConifold.numTriangles → ℂ) :
    ∑ p : Fin n → Fin (lineGraph e v).numVertices, (∏ j, γ j ((lineGraph e v).place (p j))) *
      (lineGraph e v).fixedIntegral w (fun i => ((List.finRange n).filter fun j => p j = i).map a) =
        -(t ^ 2)⁻¹ * lineSum w a γ / 4 := by
  have hne (u : Fin 2) : u + 1 ≠ u := (show ∀ w : Fin 2, w + 1 ≠ w by decide) u
  obtain ⟨u, hu, hI⟩ : ∃ u : Fin 2,
      (∀ i, (lineGraph e v).place i =
        if i = u then ⟨0, Nat.two_pos⟩ else ⟨1, Nat.one_lt_two⟩) ∧
      ∀ a : Fin 2 → List ℕ, (lineGraph e v).fixedIntegral w a =
        -(t ^ 2)⁻¹ * (endFactor (w ⟨0, Nat.two_pos⟩) (a u) *
          endFactor (w ⟨1, Nat.one_lt_two⟩) (a (u + 1))) / 4 := by
    rcases GopakumarVafa.interiorSide_eq_or e with rfl | rfl
    · exact ⟨v, fun _ => rfl, fixedIntegral_lineGraph_conifold ht h0 h1 _ _⟩
    · refine ⟨v + 1, fun i => ?_, fun a => ?_⟩
      · have : i = v ∨ i = v + 1 := (show ∀ v c : Fin 2, c = v ∨ c = v + 1 by decide) v i
        rcases this with h | h <;> simp only [h, if_true, hne, (hne v).symm, if_false] <;> rfl
      · rw [fixedIntegral_lineGraph_conifold ht h0 h1, mul_comm (markedVertexContribution _ _ _ _),
          (show ∀ v : Fin 2, v + 1 + 1 = v by decide) v]
        rfl
  let ψ : Bool ≃ Fin 2 :=
    { toFun := fun b => if b then u + 1 else u
      invFun := fun c => decide (c ≠ u)
      left_inv := fun b => (show ∀ (v : Fin 2) (b : Bool),
        decide ((if b then v + 1 else v) ≠ v) = b by decide) u b
      right_inv := fun c => (show ∀ v c : Fin 2,
        (if decide (c ≠ v) then v + 1 else v) = c by decide) u c }
  have h2 (b : Bool) : (ψ b = u ↔ b = false) ∧ (ψ b = u + 1 ↔ b = true) := by
    cases b <;> simp [ψ, hne, (hne _).symm]
  have h3 (b : Bool) : (if ψ b = v then e.source.1 else e.target.1) =
      if b then ⟨1, Nat.one_lt_two⟩ else ⟨0, Nat.two_pos⟩ :=
    (hu (ψ b)).trans (by cases b <;> simp [h2])
  have h4 (P c A B : ℂ) : P * (c * (A * B) / 4) = c * (P * A * B) / 4 := by ring
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin n)) ψ), mul_sum, sum_div]
  refine sum_congr rfl fun q _ => ?_
  rw [hI]
  simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq,
    h2, h3]
  exact h4 _ _ _ _

end ZeroSection

section DegreeOne

variable {u : Fin 3 → ℂ} (hu : resolvedConifold.torusWeight u ⟨0, Nat.two_pos⟩ 1 ≠ 0)
include hu

/-- **The maps of degree one and genus zero** with any insertions: the zero section, the marked
points on either end. -/
theorem fixedIntegral_degree_one {n : ℕ} (a : Fin n → ℕ)
    (γ : Fin n → Fin resolvedConifold.numTriangles → ℂ) :
    resolvedConifold.fixedIntegral u 0 (conifoldClass 1) a γ =
      -(resolvedConifold.torusWeight u ⟨0, Nat.two_pos⟩ 1 ^ 2)⁻¹ *
        lineSum (resolvedConifold.torusWeight u) a γ := by
  classical
  have hcl (e : resolvedConifold.InteriorSide) : curveClass e = conifoldClass 1 :=
    (GopakumarVafa.curveClass_conifold e).trans (one_nsmul _).symm
  have huniv : (Set.univ : Set resolvedConifold.InteriorSide) =
      {conifoldCurve, conifoldCurve.swap} :=
    (Set.eq_univ_of_forall GopakumarVafa.interiorSide_eq_or).symm
  have : Finite resolvedConifold.InteriorSide :=
    Set.finite_univ_iff.1 (huniv ▸ Set.toFinite _)
  let _ := Fintype.ofFinite resolvedConifold.InteriorSide
  have hcard : Fintype.card resolvedConifold.InteriorSide = 2 := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, huniv,
      Set.ncard_pair GopakumarVafa.conifoldCurve_swap_ne.symm]
  rw [fixedIntegral, if_neg (GopakumarVafa.conifoldClass_ne_zero one_ne_zero),
    finsum_lineGraph (0, 0) curveClass_origin hcl fun Γ =>
      ∑ p : Fin n → Fin Γ.numVertices, (∏ j, γ j (Γ.place (p j))) *
        Γ.fixedIntegral (resolvedConifold.torusWeight u)
          fun v => ((List.finRange n).filter fun j => p j = v).map a]
  simp only [sum_lineGraph_conifold hu rfl (torusWeight_target u conifoldCurve), Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, hcard, Fintype.card_fin]
  norm_num
  ring

/-- **The maps of degree one and genus one**: an elliptic curve at one end of the zero section. -/
theorem fixedIntegral_degree_one_elliptic :
    resolvedConifold.fixedIntegral u 1 (conifoldClass 1) ![] ![] = 1 / 12 := by
  have h : u = ![u 0, u 1, u 0 + u 1 + (u 2 - u 0 - u 1)] := funext fun i => by fin_cases i <;> simp
  rw [h, StatementNotions.GromovWitten.torusWeight_resolvedConifold] at hu
  rw [h]
  exact StatementNotions.GromovWitten.fixedIntegral_elliptic hu _ _

end DegreeOne

/-! ### The invariants -/

section Descendants

variable (X : ToricTriangulation)

/-- **The values of an invariant**: for complex numbers `s₁`, `s₂` without algebraic relations it is
the integral over the fixed maps at `(s₁, s₂, 0)`. -/
theorem descendantInvariant_value {s : Fin 2 → ℂ} (hs : AlgebraicIndependent ℚ s) (g : ℕ)
    (β : ℤ × ℤ →₀ ℤ) {n : ℕ} (a : Fin n → ℕ) : ∃ φ : EquivariantField →+* ℂ,
      (∀ i, φ (equivariantParameter i) = s i) ∧ ∀ γ : Fin n → Fin X.numTriangles → EquivariantField,
        φ (X.descendantInvariant g β a γ) =
          X.fixedIntegral ![s 0, s 1, 0] g β a fun j σ => φ (γ j σ) := by
  refine ⟨IsFractionRing.lift (A := MvPolynomial (Fin 2) ℚ) (g := (MvPolynomial.aeval s).toRingHom)
    hs, fun i => by simp [equivariantParameter], fun γ => ?_⟩
  rw [map_descendantInvariant]
  congr 1
  exact funext fun i => by fin_cases i <;> simp [equivariantParameter]

/-- No maps with marked points are counted outside the monoid of the invariant curves. -/
theorem descendantInvariant_eq_zero (g : ℕ) (β : ℤ × ℤ →₀ ℤ) {n : ℕ} (a : Fin n → ℕ)
    (γ : Fin n → Fin X.numTriangles → EquivariantField) (hβ : β ∉ X.invariantCurveMonoid) :
    X.descendantInvariant g β a γ = 0 :=
  descendantInvariant_eq_iff.2 fun φ => by rw [map_zero, fixedIntegral_eq_zero _ _ hβ]

/-- No maps are counted outside the monoid of the invariant curves. -/
theorem gwInvariant_eq_zero (g : ℕ) (β : ℤ × ℤ →₀ ℤ) (hβ : β ∉ X.invariantCurveMonoid) :
    X.gwInvariant g β = 0 :=
  descendantInvariant_eq_zero X g β _ _ hβ

/-- There are no constant maps where no curve is stable. -/
theorem descendantInvariant_unstable {g n : ℕ} (h : 2 * g + n ≤ 2) (a : Fin n → ℕ)
    (γ : Fin n → Fin X.numTriangles → EquivariantField) : X.descendantInvariant g 0 a γ = 0 :=
  descendantInvariant_eq_iff.2 fun φ => by rw [map_zero, fixedIntegral_unstable _ h]

/-- The triple product of the constant maps is Bott's residue sum. -/
theorem descendantInvariant_triple (γ : Fin 3 → Fin X.numTriangles → EquivariantField) :
    X.descendantInvariant 0 0 ![0, 0, 0] γ =
      ∑ σ, (γ 0 σ * γ 1 σ * γ 2 σ) / ∏ i, X.tangentWeight σ i :=
  descendantInvariant_eq_iff.2 fun φ => by simp [fixedIntegral_triple, map_tangentWeight]

/-- In class zero `⟨τ₁(γ₀) γ₁ γ₂⟩` is zero. -/
theorem descendantInvariant_psi_three (γ : Fin 3 → Fin X.numTriangles → EquivariantField) :
    X.descendantInvariant 0 0 ![1, 0, 0] γ = 0 :=
  descendantInvariant_eq_iff.2 fun φ => by rw [map_zero, fixedIntegral_psi_three]

/-- **Constant maps of elliptic curves** with one marked point: `⟨τ₀(γ)⟩` integrates `γ` against
`-c₂ / 24`, and `⟨τ₁(1)⟩` is the Euler number over `24`. -/
theorem descendantInvariant_elliptic (γ : Fin X.numTriangles → EquivariantField) :
    X.descendantInvariant 1 0 ![0] ![γ] =
        -∑ σ, γ σ * (∑ i, (X.tangentWeight σ i)⁻¹) / 24 ∧
      X.descendantInvariant 1 0 ![1] ![fun _ => 1] = (X.numTriangles : EquivariantField) / 24 := by
  have h (φ : EquivariantField →+* ℂ) := fixedIntegral_elliptic (X := X)
    (φ ∘ ![equivariantParameter 0, equivariantParameter 1, 0]) fun σ i => by
      rw [← map_tangentWeight]
      exact (map_ne_zero φ).2 (X.tangentWeight_ne_zero σ i)
  have hm (φ : EquivariantField →+* ℂ) (γ : Fin X.numTriangles → EquivariantField) :
      (fun j : Fin 1 => φ ∘ (![γ] : Fin 1 → _) j) = ![φ ∘ γ] :=
    funext fun j => by fin_cases j; rfl
  have h24 (φ : EquivariantField →+* ℂ) : φ 24 = 24 := map_ofNat φ 24
  refine ⟨descendantInvariant_eq_iff.2 fun φ => ?_, descendantInvariant_eq_iff.2 fun φ => ?_⟩
  · rw [hm, (h φ _).1]
    simp [h24, map_tangentWeight]
  · rw [hm, (h φ _).2]
    simp [h24, div_eq_mul_inv]

/-- **Constant maps of genus two**: `1 / 5760` at each fixed point, that is `(-1)^g χ(X) / 2` times
`∫ λ₁³ = 1 / 2880`.  The hypothesis `H` is proved in `GromovWitten.hasHodgeNumbers`. -/
theorem gwInvariant_constant_genus_two (H : HasHodgeNumbers 2) :
    X.gwInvariant 2 0 = algebraMap ℚ EquivariantField (X.numTriangles / 5760) := by
  rw [gwInvariant_class_zero, Finset.sum_congr rfl fun σ _ =>
    LocalizationSanity.vertex_constant_genus_two H (X.tangentWeight_ne_zero σ)
      (X.sum_tangentWeight σ) _, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← map_natCast (algebraMap ℚ EquivariantField), ← map_mul]
  congr 1
  ring

end Descendants

/-- **The resolved conifold in degree one** with any insertions: the zero section, the marked points
on either end. -/
theorem descendantInvariant_degree_one {n : ℕ} (a : Fin n → ℕ)
    (γ : Fin n → Fin resolvedConifold.numTriangles → EquivariantField) :
    resolvedConifold.descendantInvariant 0 (conifoldClass 1) a γ =
      -(resolvedConifold.tangentWeight ⟨0, Nat.two_pos⟩ 1 ^ 2)⁻¹ *
        lineSum resolvedConifold.tangentWeight a γ := by
  refine descendantInvariant_eq_iff.2 fun φ => ?_
  have h0 := (map_ne_zero φ).2 (resolvedConifold.tangentWeight_ne_zero ⟨0, Nat.two_pos⟩ 1)
  rw [fixedIntegral_degree_one (by rwa [← map_tangentWeight])]
  have hE (u : Fin 3 → EquivariantField) (s : Multiset ℕ) :
      φ (endFactor u s) = endFactor (fun i => φ (u i)) s := by
    rw [endFactor, FixedLocus.map_markedVertexContribution]
    exact congrArg (fun z : Fin 1 → ℂ => markedVertexContribution 0 _ z s)
      (funext fun j => by fin_cases j; rfl)
  simp only [map_mul, map_neg, map_inv₀, map_pow, map_sum, map_prod, hE, map_tangentWeight]
  rfl

/-- The weight of the zero section at the second fixed point is opposite. -/
theorem tangentWeight_one : resolvedConifold.tangentWeight ⟨1, Nat.one_lt_two⟩ 1 =
    -resolvedConifold.tangentWeight ⟨0, Nat.two_pos⟩ 1 :=
  tangentWeight_target conifoldCurve

/-- One marked point on the zero section: `((-t) ^ a γ(p₀) - t ^ a γ(p₁)) / t`, which is the degree
of `γ` on the line for `a = 0`. -/
theorem descendantInvariant_one_point (a : ℕ)
    (γ : Fin resolvedConifold.numTriangles → EquivariantField) :
    resolvedConifold.descendantInvariant 0 (conifoldClass 1) ![a] ![γ] =
      ((-resolvedConifold.tangentWeight ⟨0, Nat.two_pos⟩ 1) ^ a * γ ⟨0, Nat.two_pos⟩ -
        resolvedConifold.tangentWeight ⟨0, Nat.two_pos⟩ 1 ^ a * γ ⟨1, Nat.one_lt_two⟩) /
        resolvedConifold.tangentWeight ⟨0, Nat.two_pos⟩ 1 := by
  rw [descendantInvariant_degree_one, lineSum,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
  have h0 := resolvedConifold.tangentWeight_ne_zero ⟨0, Nat.two_pos⟩ 1
  simp [endFactor, markedVertexContribution, vertexContribution, tangentWeight_one]
  field_simp
  ring

/-- The dilaton equation for the zero section: `⟨τ₁(1)⟩ = -2`. -/
theorem descendantInvariant_dilaton :
    resolvedConifold.descendantInvariant 0 (conifoldClass 1) ![1] ![fun _ => 1] = -2 := by
  rw [descendantInvariant_one_point]
  have h0 := resolvedConifold.tangentWeight_ne_zero ⟨0, Nat.two_pos⟩ 1
  field_simp
  ring

/-- The divisor equation: two classes give the product of their degrees on the line. -/
theorem descendantInvariant_two_point
    (γ δ : Fin resolvedConifold.numTriangles → EquivariantField) :
    resolvedConifold.descendantInvariant 0 (conifoldClass 1) ![0, 0] ![γ, δ] =
      resolvedConifold.descendantInvariant 0 (conifoldClass 1) ![0] ![γ] *
        resolvedConifold.descendantInvariant 0 (conifoldClass 1) ![0] ![δ] := by
  rw [descendantInvariant_one_point, descendantInvariant_one_point, descendantInvariant_degree_one,
    lineSum, ← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  have h0 := resolvedConifold.tangentWeight_ne_zero ⟨0, Nat.two_pos⟩ 1
  simp [endFactor, Finset.filter_insert, Finset.filter_singleton, Fin.univ_succ]
  have h2 : ∀ (w : Fin 3 → EquivariantField) (z : EquivariantField),
      markedVertexContribution 0 w ![z] (0 ::ₘ {0}) = z⁻¹ := fun w z =>
    (LocalizationSanity.markedVertex_values w z 0).2.1
  have h1 : ∀ (w : Fin 3 → EquivariantField) (z : EquivariantField),
      markedVertexContribution 0 w ![z] {0} = 1 := fun w z => by
    rw [(LocalizationSanity.markedVertex_values w z 0).1, pow_zero]
  simp [h1, h2, vertex_zero_one, tangentWeight_one]
  field_simp
  ring

/-- Marked points together at the end of a line form a stable component with the node: the
values for `τ₁τ₀`, `τ₀τ₀τ₀` and `τ₁τ₀τ₀`. -/
theorem markedVertex_components {K : Type*} [Field K] [Algebra ℚ K] (w : Fin 3 → K) (z : K) :
    markedVertexContribution 0 w ![z] {1, 0} = 0 ∧
      markedVertexContribution 0 w ![z] {0, 0, 0} = z⁻¹ ^ 2 ∧
      markedVertexContribution 0 w ![z] {1, 0, 0} = z⁻¹ := by
  have h2 : ∀ k : Fin 1 → Fin 3,
      psiNumber 0 ((Finset.univ.val.map fun j => (k j : ℕ)) + {1, 0}) = 0 := by decide +kernel
  have h3 : ∀ k : Fin 1 → Fin 4,
      psiNumber 0 ((Finset.univ.val.map fun j => (k j : ℕ)) + {0, 0, 0}) =
        if k = fun _ => 1 then 1 else 0 := by decide +kernel
  have h4 : ∀ k : Fin 1 → Fin 4,
      psiNumber 0 ((Finset.univ.val.map fun j => (k j : ℕ)) + {1, 0, 0}) =
        if k = fun _ => 0 then 1 else 0 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [markedVertexContribution, if_neg (by simp), if_neg (by simp)] <;>
    simp only [hodgeIntegral_zero_prod_dual]
  · change _ * ∑ k : Fin 1 → Fin 3, _ = _
    simp only [h2]
    simp
  · change _ * ∑ k : Fin 1 → Fin 4, _ = _
    simp only [h3]
    simp [apply_ite (algebraMap ℚ K)]
  · change _ * ∑ k : Fin 1 → Fin 4, _ = _
    simp only [h4]
    simp [apply_ite (algebraMap ℚ K)]

/-- The class `H` of Fang–Zong by its restrictions: zero at the first fixed point and
`s₁ + s₂` at the second. -/
abbrev hyperplane : Fin resolvedConifold.numTriangles → EquivariantField :=
  ![0, equivariantParameter 0 + equivariantParameter 1]

/-- The restrictions of `H` differ by minus the weight of the zero section at its first end. -/
theorem hyperplane_values : hyperplane ⟨0, Nat.two_pos⟩ = 0 ∧
    hyperplane ⟨1, Nat.one_lt_two⟩ = -resolvedConifold.tangentWeight ⟨0, Nat.two_pos⟩ 1 := by
  refine ⟨rfl, ?_⟩
  rw [tangentWeight_resolvedConifold.2.1]
  exact (by ring : equivariantParameter 0 + equivariantParameter 1 =
    -(-equivariantParameter 0 - equivariantParameter 1))

/-- `H` has degree one on the zero section, so by the divisor equation all of `N_(0,1)`,
`⟨H⟩`, `⟨H, H⟩` and `⟨H, H, H⟩` are one: the last two meet the stable components. -/
theorem gwInvariant_hyperplane :
    resolvedConifold.gwInvariant 0 (conifoldClass 1) 1 ![hyperplane] = 1 ∧
      resolvedConifold.gwInvariant 0 (conifoldClass 1) 2 ![hyperplane, hyperplane] = 1 ∧
      resolvedConifold.gwInvariant 0 (conifoldClass 1) 3 ![hyperplane, hyperplane, hyperplane] =
        1 := by
  have h0 := resolvedConifold.tangentWeight_ne_zero ⟨0, Nat.two_pos⟩ 1
  have h1 : resolvedConifold.gwInvariant 0 (conifoldClass 1) 1 ![hyperplane] = 1 := by
    rw [gwInvariant, show (fun _ : Fin 1 => 0) = ![0] from Matrix.vec_single_eq_const 0 |>.symm,
      descendantInvariant_one_point, hyperplane_values.1, hyperplane_values.2]
    field_simp
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [gwInvariant,
      show (fun _ : Fin 2 => 0) = ![0, 0] from funext fun i => by fin_cases i <;> rfl,
      descendantInvariant_two_point, show (![0] : Fin 1 → ℕ) = fun _ => 0 from
        Matrix.vec_single_eq_const 0]
    exact (congrArg₂ (· * ·) h1 h1).trans (one_mul _)
  · rw [gwInvariant, descendantInvariant_degree_one, lineSum,
      Finset.sum_eq_single (fun _ => true)]
    · have hT : (Finset.univ.filter fun _ : Fin 3 => true = true).val.map (fun _ => 0) =
          ({0, 0, 0} : Multiset ℕ) := by decide
      have hF : (Finset.univ.filter fun _ : Fin 3 => true = false).val.map (fun _ => 0) =
          (0 : Multiset ℕ) := by decide
      simp only [endFactor, Bool.true_eq_false, Finset.filter_true, Finset.filter_false] at hT hF ⊢
      simp only [hT, hF, vertex_zero_one, (markedVertex_components _ _).2.1, Fin.prod_univ_three]
      simp [hyperplane_values.2, tangentWeight_one]
      field_simp
    · intro q _ hq
      obtain ⟨j, hj⟩ : ∃ j, q j = false := by
        by_contra hc
        exact hq (funext fun j => by simpa using not_exists.1 hc j)
      refine mul_eq_zero_of_left (mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
        _) _
      rw [hj]
      fin_cases j <;> exact hyperplane_values.1
    · simp

/-- The dilaton equation with insertions: `⟨τ₁(1) τ₀(H)⟩` and `⟨τ₁(1) τ₀(H) τ₀(H)⟩` are
`2g - 2 + n` times the invariants without the first marked point, `-1` and `0`. -/
theorem descendantInvariant_dilaton_marked :
    resolvedConifold.descendantInvariant 0 (conifoldClass 1) ![1, 0] ![fun _ => 1, hyperplane] =
        -1 ∧
      resolvedConifold.descendantInvariant 0 (conifoldClass 1) ![1, 0, 0]
        ![fun _ => 1, hyperplane, hyperplane] = 0 := by
  have h0 := resolvedConifold.tangentWeight_ne_zero ⟨0, Nat.two_pos⟩ 1
  have hs := hyperplane_values.1
  have ht := hyperplane_values.2
  refine ⟨?_, ?_⟩
  · rw [descendantInvariant_degree_one, lineSum,
      Finset.sum_eq_add (![false, true] : Fin 2 → Bool) (fun _ => true) (by decide)]
    · have e1 : (Finset.univ.filter fun j => (![false, true] : Fin 2 → Bool) j = false).val.map
          ![1, 0] = ({1} : Multiset ℕ) := by decide
      have e2 : (Finset.univ.filter fun j => (![false, true] : Fin 2 → Bool) j = true).val.map
          ![1, 0] = ({0} : Multiset ℕ) := by decide
      have e3 : (Finset.univ.filter fun _ : Fin 2 => true = false).val.map ![1, 0] =
          (0 : Multiset ℕ) := by decide
      have e4 : (Finset.univ.filter fun _ : Fin 2 => true = true).val.map ![1, 0] =
          ({1, 0} : Multiset ℕ) := by decide
      simp only [endFactor, Bool.true_eq_false, Finset.filter_true, Finset.filter_false] at e3 e4 ⊢
      simp only [e1, e2, e3, e4, LocalizationSanity.markedVertex_end,
        (markedVertex_components _ _).1, Fin.prod_univ_two]
      simp [ht, tangentWeight_one]
      field_simp
    · intro q _ hq
      have key : ∀ q : Fin 2 → Bool, q ≠ ![false, true] ∧ q ≠ (fun _ => true) → q 1 = false := by
        decide
      refine mul_eq_zero_of_left (mul_eq_zero_of_left
        (Finset.prod_eq_zero (Finset.mem_univ 1) ?_) _) _
      simp [key q hq, hs]
    · simp
    · simp
  · rw [descendantInvariant_degree_one, lineSum,
      Finset.sum_eq_add (![false, true, true] : Fin 3 → Bool) (fun _ => true) (by decide)]
    · have e1 : (Finset.univ.filter fun j =>
          (![false, true, true] : Fin 3 → Bool) j = false).val.map ![1, 0, 0] =
          ({1} : Multiset ℕ) := by decide
      have e2 : (Finset.univ.filter fun j =>
          (![false, true, true] : Fin 3 → Bool) j = true).val.map ![1, 0, 0] =
          ({0, 0} : Multiset ℕ) := by decide
      have e3 : (Finset.univ.filter fun _ : Fin 3 => true = false).val.map ![1, 0, 0] =
          (0 : Multiset ℕ) := by decide
      have e4 : (Finset.univ.filter fun _ : Fin 3 => true = true).val.map ![1, 0, 0] =
          ({1, 0, 0} : Multiset ℕ) := by decide
      simp only [endFactor, Bool.true_eq_false, Finset.filter_true, Finset.filter_false] at e3 e4 ⊢
      simp only [e1, e2, e3, e4, LocalizationSanity.markedVertex_end,
        (LocalizationSanity.markedVertex_values _ _ 0).2.1, vertex_zero_one,
        (markedVertex_components _ _).2.2, Fin.prod_univ_three]
      simp [ht, tangentWeight_one]
    · intro q _ hq
      have key : ∀ q : Fin 3 → Bool, q ≠ ![false, true, true] ∧ q ≠ (fun _ => true) →
          q 1 = false ∨ q 2 = false := by decide
      refine mul_eq_zero_of_left (mul_eq_zero_of_left ?_ _) _
      rcases key q hq with h | h
      · exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [h, hs])
      · exact Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [h, hs])
    · simp
    · simp

/-! ### Invariants without marked points -/

/-- The zero section of the resolved conifold is one curve of genus zero. -/
theorem gwInvariant_resolvedConifold :
    resolvedConifold.gwInvariant 0 (conifoldClass 1) = 1 := by
  have h0 := resolvedConifold.tangentWeight_ne_zero ⟨0, Nat.two_pos⟩ 1
  rw [gwInvariant, descendantInvariant_degree_one, lineSum, Fintype.sum_unique]
  simp [endFactor, vertex_zero_one, tangentWeight_one]
  field_simp

/-- Two-fold covers of the zero section: `1 / 8` in genus zero and `1 / 24` in genus one. -/
theorem gwInvariant_degree_two :
    resolvedConifold.gwInvariant 0 (conifoldClass 2) = algebraMap ℚ EquivariantField (1 / 8) ∧
      resolvedConifold.gwInvariant 1 (conifoldClass 2) =
        algebraMap ℚ EquivariantField (1 / 24) := by
  rw [GopakumarVafa.gwInvariant_conifoldClass (hasHodgeNumbers_one.mono zero_le_one) two_pos,
    GopakumarVafa.gwInvariant_conifoldClass hasHodgeNumbers_one two_pos,
    GopakumarVafa.conifoldNumber_zero, GopakumarVafa.conifoldNumber_of_pos one_ne_zero]
  norm_num [bernoulli_two]

/-- The six oriented lines of local `ℙ²` have the class of a line and normal degrees one and minus
three. -/
theorem localPlane_side_class (e : ToricThreefoldSanity.localPlane.InteriorSide) :
    curveClass e = curveClass ToricThreefoldSanity.planeLine ∧
      (e.normalDegree = (1, -3) ∨ e.normalDegree = (-3, 1)) := by
  have key : ∀ a b : Fin 3 × Fin 3, ToricThreefoldSanity.localPlane.Adjacent a b →
      (a, b) = ((0, 2), (1, 0)) ∨ (a, b) = ((1, 0), (0, 2)) ∨ (a, b) = ((1, 2), (2, 0)) ∨
      (a, b) = ((2, 0), (1, 2)) ∨ (a, b) = ((2, 2), (0, 0)) ∨ (a, b) = ((0, 0), (2, 2)) := by
    unfold Adjacent
    decide
  obtain ⟨x, hx⟩ := e
  rcases key x.1 x.2 hx with h | h | h | h | h | h <;> obtain rfl : x = _ := h <;>
    refine ⟨?_, ?_⟩ <;>
    simp [curveClass, ToricThreefoldSanity.planeLine, ToricThreefoldSanity.localPlane,
      InteriorSide.source, InteriorSide.target, InteriorSide.start, InteriorSide.finish,
      InteriorSide.normalDegree, InteriorSide.framing, apex, planeDet] <;> abel

/-- A line in a plane counts once, with a quarter for each of the four numberings of its graph. -/
theorem fixedIntegral_plane_line {X : ToricTriangulation} (φ : EquivariantField →+* ℂ)
    (e : X.InteriorSide) (hn : e.normalDegree = (1, -3) ∨ e.normalDegree = (-3, 1)) (v : Fin 2) :
    (lineGraph e v).fixedIntegral (fun σ i => φ (X.tangentWeight σ i)) (fun _ => []) = 1 / 4 := by
  have ht := X.tangentWeight_ne_zero e.source.1 e.source.2
  have hk (i : Fin 3) (hi : i ≠ 0) (k : ℤ) : X.tangentWeight e.source.1 (e.source.2 + i) -
      k * X.tangentWeight e.source.1 e.source.2 ≠ 0 := fun h => by
    refine X.tangentWeight_div_ne_ratCast e.source.1 (i := e.source.2) (j := e.source.2 + i)
      (by simpa using hi) k ?_
    rw [div_eq_iff ht, Rat.cast_intCast]
    exact sub_eq_zero.1 h
  have hsum := tangentWeight_sum X e.source.1 e.source.2
  have hc : FixedLocus.edgeClass (X.tangentWeight e.source.1 e.source.2)
      (fun i => X.tangentWeight e.source.1 (e.source.2 + i))
        ![2, e.normalDegree.1, e.normalDegree.2] 1 =
      -(X.tangentWeight e.source.1 e.source.2 ^ 2)⁻¹ := by
    have := FixedLocus.edgeClass_eq_edgeContribution
      (a := fun i => X.tangentWeight e.source.1 (e.source.2 + i))
      (l := ![2, e.normalDegree.1, e.normalDegree.2]) (by simpa using ht) rfl one_ne_zero
      fun i hi k _ => by simpa using hk i hi k
    simp only [add_zero] at this
    refine this.trans ?_
    have h1 := hk 1 one_ne_zero
    have h2 := hk 2 (by decide)
    rcases hn with hn | hn <;> rw [hn]
    · rw [show X.tangentWeight e.source.1 (e.source.2 + 2) =
        -X.tangentWeight e.source.1 e.source.2 - X.tangentWeight e.source.1 (e.source.2 + 1) by
          linear_combination hsum]
      exact LocalizationSanity.edge_plane _ _ (by simpa using h1 0) (by simpa using h1 1)
    · rw [show X.tangentWeight e.source.1 (e.source.2 + 1) =
        -X.tangentWeight e.source.1 e.source.2 - X.tangentWeight e.source.1 (e.source.2 + 2) by
          linear_combination hsum,
        ← LocalizationSanity.edge_plane _ (X.tangentWeight e.source.1 (e.source.2 + 2))
          (by simpa using h2 0) (by simpa using h2 1)]
      unfold edgeContribution
      simp
      ring
  rw [fixedIntegral_lineGraph _ _ _ ((map_ne_zero φ).2 ht)
    ((map_ne_zero φ).2 (X.tangentWeight_ne_zero _ _)) rfl rfl, ← FixedLocus.map_edgeClass, hc,
    Multiset.coe_nil, vertex_zero_one, vertex_zero_one, tangentWeight_target]
  have := (map_ne_zero φ).2 ht
  simp
  field_simp

/-- **Local `ℙ²` has three lines** in degree one, counted with the obstruction. -/
theorem gwInvariant_localPlane :
    ToricThreefoldSanity.localPlane.gwInvariant 0 (curveClass ToricThreefoldSanity.planeLine) =
      3 := by
  refine descendantInvariant_eq_iff.2 fun φ => ?_
  have : Finite ToricThreefoldSanity.localPlane.InteriorSide := Subtype.finite
  let _ := Fintype.ofFinite ToricThreefoldSanity.localPlane.InteriorSide
  have hcard : Fintype.card ToricThreefoldSanity.localPlane.InteriorSide = 6 := by
    rw [← Nat.card_eq_fintype_card, ToricThreefoldSanity.localPlane_card_interiorSide]
  have hline (e : ToricThreefoldSanity.localPlane.InteriorSide) (v : Fin 2) :
      (lineGraph e v).fixedIntegral (ToricThreefoldSanity.localPlane.torusWeight
        (φ ∘ ![equivariantParameter 0, equivariantParameter 1, 0])) (fun _ => []) = 1 / 4 := by
    rw [← fixedIntegral_plane_line φ e (localPlane_side_class e).2 v]
    exact congrArg (fun w => (lineGraph e v).fixedIntegral w _)
      (funext₂ fun σ i => (map_tangentWeight _ φ σ i).symm)
  rw [fixedIntegral, if_neg fun h =>
    curveClass_ne_zero _ (lineGraph ToricThreefoldSanity.planeLine 0)
      ((curveClass_lineGraph _ _ one_pos).trans ((one_nsmul _).trans h)),
    finsum_lineGraph (1, 0) (fun e => ?_) (fun e => (localPlane_side_class e).1) fun Γ =>
      ∑ p : Fin 0 → Fin Γ.numVertices, (∏ j, (φ ∘ fun _ => 1) (Γ.place (p j))) *
        Γ.fixedIntegral _ fun v => ((List.finRange 0).filter fun j => p j = v).map fun _ => 0]
  · simp [hline, hcard]
    norm_num [show φ 3 = 3 from map_ofNat φ 3]
  · rw [(localPlane_side_class e).1, ToricThreefoldSanity.localPlane_curveClass.2.2.1]

/-! ### The classes of Fang and Zong -/

/-- The weights at the two fixed points of the conifold are the images of linear forms, and their
products are `-(s₁ + s₂) s₁ s₂` and its negative. Under `s₁ ↦ P v`, `s₂ ↦ Q v` these are
Fang–Zong's `Δ^α = (-1)^(α+1) (P + Q) P Q v³`. -/
theorem eulerClass_fangZong (P Q : ℚ) (α : Fin resolvedConifold.numTriangles) :
    ∃ e : MvPolynomial (Fin 2) ℚ,
      algebraMap _ EquivariantField e = ∏ i, resolvedConifold.tangentWeight α i ∧
        MvPolynomial.aeval ![Polynomial.C P * Polynomial.X, Polynomial.C Q * Polynomial.X] e =
          Polynomial.C ((-1) ^ ((α : ℕ) + 1) * (P + Q) * P * Q) * Polynomial.X ^ 3 := by
  refine ⟨(-1) ^ ((α : ℕ) + 1) * (MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.X 0 *
    MvPolynomial.X 1, ?_, ?_⟩
  · rw [Fin.prod_univ_three]
    fin_cases α <;>
      simp [tangentWeight, resolvedConifold, conifoldVertex, equivariantParameter] <;> ring
  · simp
    ring

/-- The classes of the fixed points over their Euler classes: `φ₁ = H / (s₁ + s₂)` and
`φ₀ = 1 - φ₁`, idempotents with sum one. -/
theorem canonicalBasis (σ : Fin resolvedConifold.numTriangles) :
    hyperplane σ / (equivariantParameter 0 + equivariantParameter 1) =
      (if σ = ⟨1, Nat.one_lt_two⟩ then 1 else 0) ∧
    (hyperplane σ - (equivariantParameter 0 + equivariantParameter 1)) /
        -(equivariantParameter 0 + equivariantParameter 1) =
      (if σ = ⟨0, Nat.two_pos⟩ then 1 else 0) := by
  have ht : equivariantParameter 0 + equivariantParameter 1 ≠ 0 := by
    have h := resolvedConifold.tangentWeight_ne_zero ⟨0, Nat.two_pos⟩ 1
    rwa [← neg_ne_zero, ← hyperplane_values.2] at h
  obtain rfl | rfl : σ = ⟨0, Nat.two_pos⟩ ∨ σ = ⟨1, Nat.one_lt_two⟩ :=
    (show ∀ σ : Fin 2, σ = 0 ∨ σ = 1 by decide) σ
  · rw [hyperplane_values.1, if_neg fun h => absurd (congrArg Fin.val h) (by decide), if_pos rfl,
      zero_div, zero_sub, div_self (neg_ne_zero.2 ht)]
    exact ⟨rfl, rfl⟩
  · rw [show hyperplane ⟨1, Nat.one_lt_two⟩ =
      equivariantParameter 0 + equivariantParameter 1 from rfl, if_pos rfl,
      if_neg fun h => absurd (congrArg Fin.val h) (by decide), div_self ht, sub_self,
      zero_div]
    exact ⟨rfl, rfl⟩

/-- The pairing `(γ, δ) = ⟨γ, δ, 1⟩_(0,0)` makes the fixed-point classes orthogonal, each
having square one over its Euler class. -/
theorem gwInvariant_pairing (α β : Fin resolvedConifold.numTriangles) :
    resolvedConifold.gwInvariant 0 0 3
        ![fun σ => if σ = α then 1 else 0, fun σ => if σ = β then 1 else 0, fun _ => 1] =
      if α = β then (∏ i, resolvedConifold.tangentWeight α i)⁻¹ else 0 := by
  rw [gwInvariant, show (fun _ : Fin 3 => 0) = ![0, 0, 0] from
    funext fun i => by fin_cases i <;> rfl, descendantInvariant_triple,
    Finset.sum_eq_single α]
  · split_ifs with h <;> simp [h]
  · intro σ _ hσ
    simp [hσ]
  · simp

/-- The classes of the conifold are the polynomials in `H` modulo `H (H - h)`, for
`h = s₁ + s₂` or its value `(P + Q) v`: restriction to the two fixed points has this kernel and
reaches every pair of values that agree modulo `h`. -/
theorem presentation_fangZong {R : Type*} [CommRing R] [IsDomain R] {h : R} (hh : h ≠ 0) :
    (∀ p : Polynomial R, p.eval 0 = 0 ∧ p.eval h = 0 ↔
      Polynomial.X * (Polynomial.X - Polynomial.C h) ∣ p) ∧
    ∀ a b : R, (∃ p : Polynomial R, p.eval 0 = a ∧ p.eval h = b) ↔ h ∣ b - a := by
  refine ⟨fun p => ⟨fun ⟨h0, h1⟩ => ?_, ?_⟩, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨q, rfl⟩ : Polynomial.X ∣ p :=
      Polynomial.X_dvd_iff.2 (by rwa [Polynomial.coeff_zero_eq_eval_zero])
    refine mul_dvd_mul_left _ (Polynomial.dvd_iff_isRoot.2 ?_)
    simpa [hh] using h1
  · rintro ⟨q, rfl⟩
    simp
  · rintro ⟨p, rfl, rfl⟩
    simpa using p.sub_dvd_eval_sub h 0
  · rintro ⟨c, hc⟩
    exact ⟨Polynomial.C a + Polynomial.C c * Polynomial.X, by simp,
      by simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X]; linear_combination -hc⟩

/-- Localised classes of the conifold are the polynomials in `H` modulo `H (H - (s₁ + s₂))`: any
two values at the fixed points are the restrictions of one, and this is the kernel. -/
theorem localised_classes :
    (∀ γ : Fin resolvedConifold.numTriangles → EquivariantField,
      ∃ p : Polynomial EquivariantField, ∀ σ, p.eval (hyperplane σ) = γ σ) ∧
    ∀ p : Polynomial EquivariantField, (∀ σ, p.eval (hyperplane σ) = 0) ↔
      Polynomial.X * (Polynomial.X -
        Polynomial.C (equivariantParameter 0 + equivariantParameter 1)) ∣ p := by
  have ht : hyperplane ⟨1, Nat.one_lt_two⟩ ≠ 0 := by
    rw [hyperplane_values.2, neg_ne_zero]
    exact resolvedConifold.tangentWeight_ne_zero _ _
  have hall : ∀ (Pr : Fin resolvedConifold.numTriangles → Prop),
      Pr ⟨0, Nat.two_pos⟩ → Pr ⟨1, Nat.one_lt_two⟩ → ∀ σ, Pr σ := fun Pr h0 h1 σ => by
    rcases (show ∀ σ : Fin 2, σ = 0 ∨ σ = 1 by decide) σ with rfl | rfl
    exacts [h0, h1]
  refine ⟨fun γ => ?_, fun p => ?_⟩
  · obtain ⟨p, h0, h1⟩ := ((presentation_fangZong ht).2 (γ ⟨0, Nat.two_pos⟩)
      (γ ⟨1, Nat.one_lt_two⟩)).2 (IsUnit.dvd (Ne.isUnit ht))
    exact ⟨p, hall (fun σ => p.eval (hyperplane σ) = γ σ) (by rwa [hyperplane_values.1]) h1⟩
  · refine Iff.trans ?_ ((presentation_fangZong ht).1 p)
    refine ⟨fun h => ⟨?_, h _⟩, fun h => ?_⟩
    · exact hyperplane_values.1 ▸ h ⟨0, Nat.two_pos⟩
    exact hall (fun σ => p.eval (hyperplane σ) = 0) (by rw [hyperplane_values.1]; exact h.1) h.2

end GromovWitten.ToricInvariantSanity

end
