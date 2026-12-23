import Canon.AlgebraicTopology.FundamentalGroup.PresentationComplex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Real unitInterval

namespace CayleyGraph.Sanity

variable {G α : Type*} [Group G]

open Classical in
/-- The set of vertices a point of the Cayley graph is: `{g}` at the vertex `g`, empty in the
interior of an edge (an invariant used to separate points). -/
noncomputable def vertexLabel (s : α → G) : CayleyGraph G s → Set G :=
  Quot.lift (Sum.elim (fun v ↦ {v.1}) fun e ↦
    if (e.2 : ℝ) = 0 then {e.1.1} else if (e.2 : ℝ) = 1 then {e.1.1 * s e.1.2} else ∅) (by
      rintro _ _ (⟨g, a⟩ | ⟨g, a⟩) <;> simp)

/-- The edge `(g, a)` starts at the vertex `g`. Catches an edge glued at the wrong end or a
missing source identification. Catalogue: ht-def-cayley-graph. -/
theorem edgePoint_zero (s : α → G) (g : G) (a : α) :
    CayleyGraph.edgePoint s g a 0 = CayleyGraph.vertex s g :=
  Quot.sound (.source g a)

/-- The edge `(g, a)` ends at the vertex `g · s a` (right multiplication by the generator).
Catches the left-multiplication convention `s a · g`, under which the graph is not
`G`-equivariant for the left action. Catalogue: ht-def-cayley-graph. -/
theorem edgePoint_one (s : α → G) (g : G) (a : α) :
    CayleyGraph.edgePoint s g a 1 = CayleyGraph.vertex s (g * s a) :=
  Quot.sound (.target g a)

/-- Distinct group elements are distinct vertices, and an interior point of an edge is not a
vertex. Catches a carrier that collapses vertices (e.g. vertices indexed by a quotient of `G`) or
edges. Catalogue: ht-def-cayley-graph. -/
theorem vertex_injective_and_edgePoint_ne_vertex (s : α → G) :
    Function.Injective (CayleyGraph.vertex s) ∧
      ∀ (g h : G) (a : α) (t : I), (t : ℝ) ≠ 0 → (t : ℝ) ≠ 1 →
        CayleyGraph.edgePoint s g a t ≠ CayleyGraph.vertex s h := by
  refine ⟨fun g h hgh ↦ ?_, fun g h a t h0 h1 he ↦ ?_⟩
  · simpa [vertexLabel, CayleyGraph.vertex] using congrArg (vertexLabel s) hgh
  · have h0' : t ≠ 0 := fun ht ↦ h0 (by simp [ht])
    have h1' : t ≠ 1 := fun ht ↦ h1 (by simp [ht])
    simpa [vertexLabel, CayleyGraph.vertex, CayleyGraph.edgePoint, h0', h1'] using
      congrArg (vertexLabel s) he

/-- `G` acts on vertices by left multiplication. Catches a right action `g' ↦ g' g⁻¹`.
Catalogue: ht-def-cayley-graph. -/
theorem smul_vertex (s : α → G) (g h : G) :
    g • CayleyGraph.vertex s h = CayleyGraph.vertex s (g * h) :=
  rfl

/-- Hatcher's example: the Cayley graph of `ℤ` with generator `1` is the real line with vertices at
the integers. Its parametrisation `n + t` of the edge `(n, 1)` is a well-defined continuous map to
`ℝ`. Catches edges running from `n` to `n - 1`, or to any vertex other than `n + 1`, and a
non-quotient topology. Catalogue: ht-def-cayley-graph. -/
theorem exists_continuousMap_int :
    ∃ f : C(CayleyGraph (Multiplicative ℤ) fun _ : Unit ↦ Multiplicative.ofAdd 1, ℝ),
      ∀ (n : Multiplicative ℤ) (t : I), f (CayleyGraph.edgePoint _ n () t) = n.toAdd + t := by
  refine ⟨⟨Quot.lift (Sum.elim (fun v ↦ (v.1.toAdd : ℝ)) fun e ↦ e.1.1.toAdd + e.2) ?_, ?_⟩,
    fun _ _ ↦ rfl⟩
  · rintro _ _ (⟨g, a⟩ | ⟨g, a⟩) <;> simp
  · exact continuous_quot_lift _ <| continuous_sum_dom.2
      ⟨continuous_sigma fun _ ↦ by simp only [Function.comp_def, Sum.elim_inl]; fun_prop,
        continuous_sigma fun _ ↦ by simp only [Function.comp_def, Sum.elim_inr]; fun_prop⟩

end CayleyGraph.Sanity

namespace PresentationComplex.Sanity

variable {G α β : Type*} [Group G]

/-- The one-relator presentation `⟨a | a⟩`. -/
def discRel : Unit → List (Unit × Bool) := fun _ ↦ [((), true)]

/-- Degenerate case: no generators and no relators give a point. Catches extra cells (e.g. a
2-cell for the empty family). Catalogue: ht-def-presentation-complex. -/
theorem subsingleton_of_isEmpty (r : Empty → List (Empty × Bool)) :
    Subsingleton (PresentationComplex r) := by
  have key : ∀ x : PresentationComplex r,
      x = Quot.mk _ (.inl (CayleyGraph.vertex (fun _ : Empty ↦ ()) ())) := by
    intro x
    induction x using Quot.ind with
    | mk x =>
      rcases x with x | ⟨⟨_, b⟩, _⟩
      · induction x using Quot.ind with
        | mk x =>
          rcases x with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨_, a⟩, _⟩
          · rfl
          · exact a.elim
      · exact b.elim
  exact ⟨fun x y ↦ (key x).trans (key y).symm⟩

/-- Every edge of the presentation complex is a loop at the single vertex (a wedge of circles).
Catches a 1-skeleton with more than one vertex. Catalogue: ht-def-presentation-complex. -/
theorem edge_isLoop (r : β → List (α × Bool)) (a : α) :
    (Quot.mk _ (.inl (CayleyGraph.edgePoint _ () a 1)) : PresentationComplex r) =
      Quot.mk _ (.inl (CayleyGraph.edgePoint _ () a 0)) := by
  rw [CayleyGraph.Sanity.edgePoint_one, CayleyGraph.Sanity.edgePoint_zero]

/-- `⟨a | a⟩` (a disc): the boundary point `e^{2πit}` of the 2-cell is glued to the point
at parameter `t` of the loop `a`. Catches a reversed or reparametrised attaching map, or a 2-cell
attached along the wrong word. Catalogue: ht-def-presentation-complex. -/
theorem disc_boundary (t : I) (x : Metric.closedBall (0 : ℂ) 1)
    (hx : (x : ℂ) = Complex.exp (↑(2 * π * (t : ℝ)) * Complex.I)) :
    (Quot.mk _ (.inr ⟨((), ()), x⟩) : PresentationComplex discRel) =
      Quot.mk _ (.inl (CayleyGraph.edgePoint _ () () t)) :=
  Quot.sound (.fwd () () ⟨0, by simp [discRel]⟩ () rfl t x (by simpa [discRel] using hx))

/-- Non-collapse, `⟨a | ⟩` (a circle): with one generator and no relators the presentation
complex is not a point; the midpoint of the loop is not the vertex. Catches a construction that
collapses the 1-skeleton. Catalogue: ht-def-presentation-complex. -/
theorem not_subsingleton_circle :
    ¬ Subsingleton (PresentationComplex (Empty.elim : Empty → List (Unit × Bool))) := by
  intro h
  let f : PresentationComplex (Empty.elim : Empty → List (Unit × Bool)) →
      CayleyGraph Unit fun _ : Unit ↦ () :=
    Quot.lift (Sum.elim id fun p ↦ p.1.2.elim) fun _ _ h ↦ by cases h <;> exact Empty.elim ‹_›
  let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
  exact (CayleyGraph.Sanity.vertex_injective_and_edgePoint_ne_vertex _).2 () () () t
    (by norm_num [t]) (by norm_num [t])
    (congrArg f (h.elim (Quot.mk _ (.inl (CayleyGraph.edgePoint _ () () t)))
      (Quot.mk _ (.inl (CayleyGraph.vertex _ ())))))

/-- Non-collapse, `⟨a | a⟩` (a disc): the centre of the 2-cell is not identified with any point
of the graph (vertex or loop). Catches an attaching relation that collapses the 2-cell, or glues
interior points of it to the 1-skeleton. Catalogue: ht-def-presentation-complex. -/
theorem disc_centre_ne (y : CayleyGraph Unit fun _ : Unit ↦ ()) :
    (Quot.mk _ (.inr ⟨((), ()), ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩) :
      PresentationComplex discRel) ≠ Quot.mk _ (.inl y) := by
  intro h
  let f : PresentationComplex discRel → Prop :=
    Quot.lift (Sum.elim (fun _ ↦ False) fun p ↦ (p.2 : ℂ) = 0) fun _ _ h ↦ by
      cases h with
      | fwd _ _ _ _ _ _ _ hx => simp only [Sum.elim_inr, Sum.elim_inl, hx, Complex.exp_ne_zero]
      | bwd _ _ _ _ _ _ _ hx => simp only [Sum.elim_inr, Sum.elim_inl, hx, Complex.exp_ne_zero]
      | nil _ _ _ _ hx =>
        simp only [Sum.elim_inr, Sum.elim_inl, eq_iff_iff, iff_false]
        rintro h0; simp [h0] at hx
  exact (congrArg f h).mp rfl

/-- Hatcher's example: with no relators the Cayley complex is just the Cayley graph; the inclusion
of the graph into the graph with (no) 2-cells attached is a bijection. Catches extra cells or extra
identifications in the 2-cell gluing. Catalogue: ht-def-cayley-complex. -/
theorem exists_equiv_of_isEmpty (s : α → G) :
    ∃ e : CayleyGraph G s ≃ CayleyGraph.WithCells s (Empty.elim : Empty → List (α × Bool)),
      ∀ x, e x = Quot.mk _ (.inl x) :=
  ⟨{ toFun x := Quot.mk _ (.inl x)
     invFun := Quot.lift (Sum.elim id fun p ↦ p.1.2.elim) fun _ _ h ↦ by
       cases h <;> exact Empty.elim ‹_›
     left_inv _ := rfl
     right_inv := by
       intro x
       induction x using Quot.ind with
       | mk x =>
         rcases x with x | ⟨⟨_, b⟩, _⟩
         · rfl
         · exact b.elim }, fun _ ↦ rfl⟩

/-- In the Cayley complex of `⟨a | a⟩` the generator is trivial, so its edges are loops. Catches
vertex set the free group instead of the presented group. Catalogue: ht-def-cayley-complex. -/
theorem cayleyComplex_disc_edge_isLoop (g : PresentedGroup (Set.range (FreeGroup.mk ∘ discRel))) :
    (Quot.mk _ (.inl (CayleyGraph.edgePoint _ g () 1)) : CayleyComplex discRel) =
      Quot.mk _ (.inl (CayleyGraph.edgePoint _ g () 0)) := by
  have h1 : (PresentedGroup.of () : PresentedGroup (Set.range (FreeGroup.mk ∘ discRel))) = 1 :=
    PresentedGroup.one_of_mem ⟨(), rfl⟩
  rw [CayleyGraph.Sanity.edgePoint_one, CayleyGraph.Sanity.edgePoint_zero, h1, mul_one]

/-- `G` acts on 2-cells by left multiplication of the base vertex. Catches a right action or an
action that moves the cell index. Catalogue: ht-def-cayley-complex. -/
theorem smul_cell (s : α → G) (r : β → List (α × Bool)) (g h : G) (b : β)
    (x : Metric.closedBall (0 : ℂ) 1) :
    g • (show CayleyGraph.WithCells s r from Quot.mk _ (.inr ⟨(h, b), x⟩)) =
      Quot.mk _ (.inr ⟨(g * h, b), x⟩) :=
  rfl

end PresentationComplex.Sanity

namespace TorusKnot.Sanity

/-- The standard torus has radii `2` and `1`: `(1, 1) ↦ (3, 0, 0)`. Catches other radii or a
swapped coordinate. Catalogue: ht-con-torus-knot. -/
theorem standardTorusEmbedding_one : standardTorusEmbedding (1, 1) = !₂[3, 0, 0] := by
  ext i; fin_cases i <;> simp [standardTorusEmbedding]; norm_num

/-- `K_{1,2}` passes through `(-3, 0, 0)` (at `z = -1`: `(z, z²) = (-1, 1)`). Catches swapped
longitude and meridian (the swap gives `(1, -1) ↦ (1, 0, 0)` at `z = -1`, and misses `(-3, 0, 0)`).
Catalogue: ht-con-torus-knot. -/
theorem mem_torusKnot_one_two :
    !₂[-3, 0, 0] ∈ torusKnot 1 2 one_pos two_pos (Nat.coprime_one_left 2) := by
  refine ⟨Circle.exp π, ?_⟩
  have h2 : Circle.exp π ^ 2 = 1 := by rw [sq, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have h1 : ((Circle.exp π : Circle) : ℂ) = -1 := by simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  ext i; fin_cases i <;> simp [standardTorusEmbedding, h1, h2]; norm_num

/-- Non-instance: the origin (on the axis of the torus) is not on any torus knot. Catches an
embedding that meets the axis (e.g. radii `1` and `1`). Catalogue: ht-con-torus-knot. -/
theorem zero_not_mem_torusKnot (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ torusKnot m n hm hn hmn := by
  rintro ⟨z, hz⟩
  have h0 := congrArg (· 0) hz
  have h1 := congrArg (· 1) hz
  simp [standardTorusEmbedding] at h0 h1
  have hv := Complex.abs_re_le_norm ((z : ℂ) ^ n)
  simp only [norm_pow, Circle.norm_coe, one_pow] at hv
  have hc : 2 + ((z : ℂ) ^ n).re ≠ 0 := by linarith [abs_le.1 hv]
  have : (z : ℂ) ^ m = 0 :=
    Complex.ext (by simpa using h0.resolve_left hc) (by simpa using h1.resolve_left hc)
  simpa using congrArg norm this

/-- The point `(1, i)` of the torus goes to `(2, 0, 1)`: the height is the imaginary part of the
second factor, with its sign, and the second factor runs around the tube of radius `1`. Catches
the mirror embedding, whose height is the opposite one. -/
theorem standardTorusEmbedding_one_exp_pi_div_two :
    standardTorusEmbedding (1, Circle.exp (π / 2)) = !₂[2, 0, 1] := by
  have h1 : ((Circle.exp (π / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I
  ext i; fin_cases i <;> simp [standardTorusEmbedding, h1]

/-- The map of the torus into space is injective: a point of the image determines both
factors. -/
theorem standardTorusEmbedding_injective : Function.Injective standardTorusEmbedding := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp only [standardTorusEmbedding, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have hu : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (u : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this; nlinarith
  have hu' : (u' : ℂ).re ^ 2 + (u' : ℂ).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (u' : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at this; nlinarith
  have hv := abs_le.1 (Complex.abs_re_le_norm (v : ℂ))
  have hv' := abs_le.1 (Complex.abs_re_le_norm (v' : ℂ))
  rw [Circle.norm_coe] at hv hv'
  have hsq : (2 + (v : ℂ).re) ^ 2 = (2 + (v' : ℂ).re) ^ 2 := by
    have e1 : (2 + (v : ℂ).re) ^ 2 = ((2 + (v : ℂ).re) * (u : ℂ).re) ^ 2 +
        ((2 + (v : ℂ).re) * (u : ℂ).im) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hu, mul_one]
    have e2 : (2 + (v' : ℂ).re) ^ 2 = ((2 + (v' : ℂ).re) * (u' : ℂ).re) ^ 2 +
        ((2 + (v' : ℂ).re) * (u' : ℂ).im) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hu', mul_one]
    rw [e1, e2, h0, h1]
  have hre : (v : ℂ).re = (v' : ℂ).re := by nlinarith [hv.1, hv'.1]
  have hpos : (2 + (v' : ℂ).re) ≠ 0 := by linarith [hv'.1]
  rw [hre] at h0 h1
  have hvv : v = v' := Circle.ext (Complex.ext hre h2)
  have huu : u = u' := Circle.ext (Complex.ext (mul_left_cancel₀ hpos h0) (mul_left_cancel₀ hpos h1))
  rw [hvv, huu]

/-- For coprime `m` and `n` the curve `z ↦ (z ^ m, z ^ n)` on the torus meets no point twice,
so that `K_{m,n}` is a circle embedded in space. Only coprimality is used. -/
theorem injective_torusKnot_param (m n : ℕ) (hmn : m.Coprime n) :
    Function.Injective fun z : Circle ↦ standardTorusEmbedding (z ^ m, z ^ n) := by
  intro z w h
  have h' : z ^ m = w ^ m ∧ z ^ n = w ^ n := Prod.ext_iff.1 (standardTorusEmbedding_injective h)
  have hm : (z / w) ^ m = 1 := by rw [div_pow, h'.1, div_self']
  have hn : (z / w) ^ n = 1 := by rw [div_pow, h'.2, div_self']
  have := pow_gcd_eq_one.2 ⟨hm, hn⟩
  rw [Nat.Coprime.gcd_eq_one hmn, pow_one] at this
  exact div_eq_one.1 this

/-- Without coprimality the curve may run twice over its image: for `m = n = 2` the parameters
`-1` and `1` give the same point. -/
theorem not_injective_param_two_two :
    ¬ Function.Injective fun z : Circle ↦ standardTorusEmbedding (z ^ 2, z ^ 2) := by
  intro h
  have h1 : ((Circle.exp π : Circle) : ℂ) = -1 := by simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  have h2 : Circle.exp π ^ 2 = 1 := by rw [sq, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have := @h (Circle.exp π) 1 (by simp [h2])
  have h3 := congrArg (fun z : Circle => (z : ℂ)) this
  simp only [h1, Circle.coe_one] at h3
  norm_num at h3

/-- The knot `K_{2,3}` passes through the point `(1, 0, 0)` of the inner equator of the torus
(at `z = -1`, where `z ^ 2 = 1` and `z ^ 3 = -1`). -/
theorem mem_torusKnot_two_three :
    !₂[(1 : ℝ), 0, 0] ∈ torusKnot 2 3 two_pos three_pos (by decide) := by
  refine ⟨Circle.exp π, ?_⟩
  have h2 : Circle.exp π ^ 2 = 1 := by rw [sq, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have h3 : Circle.exp π ^ 3 = Circle.exp π := by rw [pow_succ, h2, one_mul]
  have h1 : ((Circle.exp π : Circle) : ℂ) = -1 := by simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  ext i; fin_cases i <;> simp [standardTorusEmbedding, h1, h2, h3]; norm_num

/-- The knot `K_{3,2}` misses the point `(1, 0, 0)`, through which `K_{2,3}` passes: the two
exponents play different parts, the first one counts the turns about the axis. -/
theorem not_mem_torusKnot_three_two :
    !₂[(1 : ℝ), 0, 0] ∉ torusKnot 3 2 three_pos two_pos (by decide) := by
  rintro ⟨z, hz⟩
  have h1 : ((Circle.exp π : Circle) : ℂ) = -1 := by simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  have he : standardTorusEmbedding (1, Circle.exp π) = !₂[(1 : ℝ), 0, 0] := by
    ext i; fin_cases i <;> simp [standardTorusEmbedding, h1]; norm_num
  have h := standardTorusEmbedding_injective (hz.trans he.symm)
  have h3 : z ^ 3 = 1 := (Prod.ext_iff.1 h).1
  have h2 : z ^ 2 = Circle.exp π := (Prod.ext_iff.1 h).2
  have hz1 : z = Circle.exp π := by
    have : z ^ 3 = z ^ 2 * z := pow_succ z 2
    rw [h3, h2] at this
    have h4 : Circle.exp π * Circle.exp π = 1 := by
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    calc z = (Circle.exp π * Circle.exp π) * z := by rw [h4, one_mul]
      _ = Circle.exp π * (Circle.exp π * z) := mul_assoc _ _ _
      _ = Circle.exp π := by rw [← this, mul_one]
  rw [hz1] at h2
  have h5 : Circle.exp π ^ 2 = 1 := by rw [sq, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  rw [h5] at h2
  have h6 := congrArg (fun z : Circle => (z : ℂ)) h2
  simp only [h1, Circle.coe_one] at h6
  norm_num at h6

/-- The map of the torus into space is continuous. -/
theorem continuous_standardTorusEmbedding : Continuous standardTorusEmbedding := by
  unfold standardTorusEmbedding
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The knot `K_{m,n}` is an embedded circle: it is the image of the circle under a continuous
injective map, for all positive coprime `m` and `n`. -/
theorem exists_continuous_injective_range_eq_torusKnot (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) :
    ∃ f : Circle → EuclideanSpace ℝ (Fin 3),
      Continuous f ∧ Function.Injective f ∧ Set.range f = torusKnot m n hm hn hmn :=
  ⟨fun z ↦ standardTorusEmbedding (z ^ m, z ^ n),
    continuous_standardTorusEmbedding.comp (by fun_prop), injective_torusKnot_param m n hmn, rfl⟩

/-- The knot `K_{1,1}` passes through the point `(0, 2, 1)` at the top of the torus (at `z = i`):
a point off the plane of the core circle, where the height is the imaginary part of `z ^ n`. -/
theorem mem_torusKnot_one_one :
    !₂[(0 : ℝ), 2, 1] ∈ torusKnot 1 1 one_pos one_pos (by decide) := by
  refine ⟨Circle.exp (π / 2), ?_⟩
  have h1 : ((Circle.exp (π / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I
  ext i; fin_cases i <;> simp [standardTorusEmbedding, h1]

/-- The knot `K_{1,1}` misses the mirror image `(0, 2, -1)` of its point `(0, 2, 1)`: the knot
is not the curve `z ↦ (z ^ m, (z ^ n)⁻¹)`, its reflection in the plane of the core circle. -/
theorem not_mem_torusKnot_one_one :
    !₂[(0 : ℝ), 2, -1] ∉ torusKnot 1 1 one_pos one_pos (by decide) := by
  rintro ⟨z, hz⟩
  have h1 : ((Circle.exp (π / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have h2 : (((Circle.exp (π / 2))⁻¹ : Circle) : ℂ) = -Complex.I := by
    rw [Circle.coe_inv, h1, Complex.inv_I]
  have he : standardTorusEmbedding (Circle.exp (π / 2), (Circle.exp (π / 2))⁻¹) =
      !₂[(0 : ℝ), 2, -1] := by
    ext i; fin_cases i <;> simp [standardTorusEmbedding, h1, h2]
  have h := standardTorusEmbedding_injective (hz.trans he.symm)
  have h3 : z ^ 1 = Circle.exp (π / 2) := (Prod.ext_iff.1 h).1
  have h4 : z ^ 1 = (Circle.exp (π / 2))⁻¹ := (Prod.ext_iff.1 h).2
  have h5 := congrArg (fun z : Circle => (z : ℂ)) (h3.symm.trans h4)
  simp only [h1, h2] at h5
  have h6 := congrArg Complex.im h5
  norm_num at h6

end TorusKnot.Sanity

namespace TorusKnotSpine.Sanity

/-- For `m = 2` the bottom circle is folded by the half-turn: `(1, 0) ~ (-1, 0)`. Catches the
rotation `e^{2πi m}` (trivial) in place of `e^{2πi/m}`.
Catalogue: ht-con-the-2-complex-x-m-n-spine-of-the-torus-knot-complement. -/
theorem mk_one_zero_eq (n : ℕ) :
    (Quot.mk _ (1, 0) : TorusKnotSpine 2 n) = Quot.mk _ (Circle.exp π, 0) := by
  have := Quot.sound (TorusKnotSpine.Rel.zero (m := 2) (n := n) 1)
  convert this using 4
  simp

open Classical in
/-- Non-instance: points of the open cylinder `S¹ × (0, 1)` are not identified with anything else.
Catches identifications in the interior (e.g. collapsing the middle circle).
Catalogue: ht-con-the-2-complex-x-m-n-spine-of-the-torus-knot-complement. -/
theorem mk_injective_interior (m n : ℕ) (p q : Circle × I) (h0 : (p.2 : ℝ) ≠ 0)
    (h1 : (p.2 : ℝ) ≠ 1) (h : (Quot.mk _ p : TorusKnotSpine m n) = Quot.mk _ q) : p = q := by
  let f : Circle × I → Option (Circle × I) := fun p ↦
    if (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 then none else some p
  have hf := congrArg (Quot.lift f (by rintro _ _ (z | z) <;> simp [f])) h
  simp only [f, h0, h1, or_self, if_false] at hf
  split_ifs at hf with hq
  exact Option.some_injective _ hf

/-- Degenerate case `m = n = 1`: neither end is collapsed (`e^{2πi} = 1`), so `X_{1,1}` is the
cylinder. Catches a construction that cones off an end, or uses a rotation other than
`e^{2πi/m}`. Catalogue: ht-con-the-2-complex-x-m-n-spine-of-the-torus-knot-complement. -/
theorem mk_injective_one_one : Function.Injective (Quot.mk (TorusKnotSpine.Rel 1 1)) := by
  intro p q h
  simpa using congrArg (Quot.lift id (by rintro _ _ (z | z) <;> simp)) h

end TorusKnotSpine.Sanity

open Real unitInterval PresentationComplex.Sanity

namespace FundamentalGroupPresentationComplexFallback

/-- The midpoint `1/2` of `I`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The boundary point `-1` of the closed unit disc. -/
noncomputable def negOne : Metric.closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩

/-- The one-relator presentation `⟨a | a⁻¹⟩`. -/
def invRel : Unit → List (Unit × Bool) := fun _ ↦ [((), false)]

/-- Test for `CayleyGraph.CellRel.fwd`: for `⟨a | a⟩` (one letter, guard holds) the midpoint of
the loop `a` is glued to the boundary point `-1 = e^{πi}` of the 2-cell, not to the fallback
point `1` (the angle `2π (i + t) / 0 = 0`). -/
theorem cellRel_fwd_disc_ne_fallback :
    CayleyGraph.CellRel (fun _ : Unit ↦ ()) discRel (.inr ⟨((), ()), negOne⟩)
        (.inl (CayleyGraph.edgePoint _ () () half)) ∧ (negOne : ℂ) ≠ 1 := by
  refine ⟨.fwd () () ⟨0, by simp [discRel]⟩ () rfl half negOne ?_, by norm_num [negOne]⟩
  have h : (↑(2 * π * ((((0 : ℕ) : ℝ) + 1 / 2) / 1)) : ℂ) * Complex.I = π * Complex.I := by
    push_cast; ring
  simp only [negOne, half, discRel, List.length_singleton, Nat.cast_one]
  rw [h, Complex.exp_pi_mul_I]

/-- Test for `CayleyGraph.CellRel.bwd`: for `⟨a | a⁻¹⟩` (one letter, guard holds) the midpoint
of the loop `a`, run backwards, is glued to the boundary point `-1 = e^{πi}` of the 2-cell, not
to the fallback point `1` (the angle `2π (i + t) / 0 = 0`). -/
theorem cellRel_bwd_inv_ne_fallback :
    CayleyGraph.CellRel (fun _ : Unit ↦ ()) invRel (.inr ⟨((), ()), negOne⟩)
        (.inl (CayleyGraph.edgePoint _ () () (σ half))) ∧ (negOne : ℂ) ≠ 1 := by
  refine ⟨.bwd () () ⟨0, by simp [invRel]⟩ () rfl half negOne ?_, by norm_num [negOne]⟩
  have h : (↑(2 * π * ((((0 : ℕ) : ℝ) + 1 / 2) / 1)) : ℂ) * Complex.I = π * Complex.I := by
    push_cast; ring
  simp only [negOne, half, invRel, List.length_singleton, Nat.cast_one]
  rw [h, Complex.exp_pi_mul_I]

/-- Test for `TorusKnotSpine.Rel.zero`: for `m = 2` (guard holds) the point `(1, 0)` is
identified with `(e^{2πi/2}, 0) = (-1, 0)`, which is not the fallback partner `(1, 0)` (the
rotation `e^{2πi/0} = 1`). -/
theorem rel_zero_two_ne_fallback (n : ℕ) :
    TorusKnotSpine.Rel 2 n (1, 0) (Circle.exp (2 * π / ((2 : ℕ) : ℝ)) * 1, 0) ∧
      (Circle.exp (2 * π / ((2 : ℕ) : ℝ)) * 1, (0 : I)) ≠ (1, 0) := by
  refine ⟨.zero 1, fun h ↦ Circle.exp_pi_ne_one ?_⟩
  have h1 := congrArg Prod.fst h
  simpa [mul_div_assoc] using h1

/-- Test for `TorusKnotSpine.Rel.one`: for `n = 2` (guard holds) the point `(1, 1)` is
identified with `(e^{2πi/2}, 1) = (-1, 1)`, which is not the fallback partner `(1, 1)` (the
rotation `e^{2πi/0} = 1`). -/
theorem rel_one_two_ne_fallback (m : ℕ) :
    TorusKnotSpine.Rel m 2 (1, 1) (Circle.exp (2 * π / ((2 : ℕ) : ℝ)) * 1, 1) ∧
      (Circle.exp (2 * π / ((2 : ℕ) : ℝ)) * 1, (1 : I)) ≠ (1, 1) := by
  refine ⟨.one 1, fun h ↦ Circle.exp_pi_ne_one ?_⟩
  have h1 := congrArg Prod.fst h
  simpa [mul_div_assoc] using h1

end FundamentalGroupPresentationComplexFallback
