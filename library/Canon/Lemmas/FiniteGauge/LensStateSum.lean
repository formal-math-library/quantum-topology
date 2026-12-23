/-
The flat colourings of the triangulated lens space by the integers modulo three, and the value
of its Dijkgraaf–Witten state sum.
-/
import Canon.Lemmas.FiniteGauge.LensSpace
import Canon.Lemmas.FiniteGauge.StateSumWeight

/-!
# The state sum of the triangulated lens space

For the complex of `Canon.Lemmas.Triangulation.LensSpace`, which triangulates a lens space, and
the cyclic group of order three, this file finds all flat colourings and evaluates the
Dijkgraaf–Witten state sum.

* `LensThreeOne.exists_eq_mul_colour_add`: a function of two vertices with values in the integers
  modulo three that is additive on the triangles of the table is a multiple of the table of
  colours plus a coboundary.  The proof propagates the vanishing of a function from the pairs
  `(0, b)` to all pairs, along the triangles; the propagation is computed on binary words.
* `LensThreeOne.flatEquiv`: the flat colourings are the colourings `k * colour + δ h`, for `k`
  modulo three and `h` a function on the vertices with `h 0 = 0`; there are `3 ^ 12` of them
  (`LensThreeOne.natCard_flatColouring`).
* `LensThreeOne.dijkgraafWitten_cocycle`, `LensThreeOne.dijkgraafWitten_cocycle_eq_I_div_sqrt`:
  the state sum for the cocycle `LensThreeOne.cocycle` is `(1 + 2 ζ) / 3 = i / √3`, where
  `ζ = exp (2 * π * I / 3)`: by gauge invariance the weight of `k * colour + δ h` is that of
  `k * colour`, which is `1` for `k = 0` and `ζ` for `k = 1, 2`.
* `LensThreeOne.dijkgraafWitten_one`: the state sum for the trivial cocycle is `1`.
-/

namespace LensThreeOne

/-- The triples of vertices `(a, b, c)`, `a < b < c`, on which a function of two vertices is
required to be additive: the triangles of the tetrahedra of the table, and the triple
`(0, 1, 6)`, which is not a triangle. -/
def relations : List (Fin 12 × Fin 12 × Fin 12) :=
  ((List.finRange 54).flatMap fun i =>
    [(facet i 0, facet i 1, facet i 2), (facet i 0, facet i 1, facet i 3),
      (facet i 0, facet i 2, facet i 3), (facet i 1, facet i 2, facet i 3)]) ++ [(0, 1, 6)]

/-- The position of the pair of vertices `(a, b)` in a binary word. -/
def bit (a b : Fin 12) : ℕ :=
  12 * a + b

/-- The position determines the pair of vertices. -/
theorem bit_injective {a b a' b' : Fin 12} (h : bit a b = bit a' b') : a = a' ∧ b = b' := by
  unfold bit at h
  have ha := a.isLt
  have hb := b.isLt
  have ha' := a'.isLt
  have hb' := b'.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

/-- One step of the propagation: if the binary word `m` marks two of the three pairs of the
triple `t`, the third pair is marked too. -/
def mark (m : ℕ) (t : Fin 12 × Fin 12 × Fin 12) : ℕ :=
  if m.testBit (bit t.1 t.2.1) && m.testBit (bit t.2.1 t.2.2) then m ||| 1 <<< bit t.1 t.2.2
  else if m.testBit (bit t.1 t.2.1) && m.testBit (bit t.1 t.2.2) then
    m ||| 1 <<< bit t.2.1 t.2.2
  else if m.testBit (bit t.2.1 t.2.2) && m.testBit (bit t.1 t.2.2) then
    m ||| 1 <<< bit t.1 t.2.1
  else m

/-- The binary word that marks the pairs `(0, b)` with `0 < b`. -/
def star : ℕ :=
  2 ^ 12 - 2

/-- The word `star` marks only pairs `(0, b)` with `0 < b`. -/
theorem testBit_star : ∀ a b : Fin 12, star.testBit (bit a b) = true → a = 0 ∧ 0 < b := by
  decide +kernel

/-- Three rounds of propagation along all triples, starting from the pairs `(0, b)`, mark every
pair `a < b`. -/
theorem testBit_mark_star : ∀ a b : Fin 12, a < b →
    (relations.foldl mark (relations.foldl mark (relations.foldl mark star))).testBit
      (bit a b) = true := by
  decide +kernel

/-- The colours of the table have the value `1` on the triple `(0, 1, 6)`. -/
theorem colour_loop : colour 0 1 + colour 1 6 - colour 0 6 = 1 := by
  decide +kernel

section Propagation

variable (x : Fin 12 → Fin 12 → ZMod 3)

/-- A function that vanishes on the marked pairs and is additive on a triple vanishes on the
pairs marked after a step of the propagation along this triple. -/
theorem eq_zero_of_testBit_mark (m : ℕ) (t : Fin 12 × Fin 12 × Fin 12)
    (hm : ∀ a b, m.testBit (bit a b) = true → x a b = 0)
    (ht : x t.1 t.2.1 + x t.2.1 t.2.2 = x t.1 t.2.2) (a b : Fin 12)
    (hab : (mark m t).testBit (bit a b) = true) : x a b = 0 := by
  have key : ∀ k : ℕ, (m ||| 1 <<< k).testBit (bit a b) = true →
      m.testBit (bit a b) = true ∨ k = bit a b := by
    intro k hk
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at hk
    exact hk
  unfold mark at hab
  split_ifs at hab with h1 h2 h3
  · rcases key _ hab with h | h
    · exact hm a b h
    · obtain ⟨rfl, rfl⟩ := bit_injective h
      rw [Bool.and_eq_true] at h1
      rw [← ht, hm _ _ h1.1, hm _ _ h1.2, add_zero]
  · rcases key _ hab with h | h
    · exact hm a b h
    · obtain ⟨rfl, rfl⟩ := bit_injective h
      rw [Bool.and_eq_true] at h2
      rw [hm _ _ h2.1, hm _ _ h2.2, zero_add] at ht
      exact ht
  · rcases key _ hab with h | h
    · exact hm a b h
    · obtain ⟨rfl, rfl⟩ := bit_injective h
      rw [Bool.and_eq_true] at h3
      rw [hm _ _ h3.1, hm _ _ h3.2, add_zero] at ht
      exact ht
  · exact hm a b hab

/-- A function that vanishes on the marked pairs and is additive on the triples of a list
vanishes on the pairs marked after the propagation along the list. -/
theorem eq_zero_of_testBit_foldl_mark (L : List (Fin 12 × Fin 12 × Fin 12)) (m : ℕ)
    (hm : ∀ a b, m.testBit (bit a b) = true → x a b = 0)
    (hL : ∀ t ∈ L, x t.1 t.2.1 + x t.2.1 t.2.2 = x t.1 t.2.2) (a b : Fin 12)
    (hab : (L.foldl mark m).testBit (bit a b) = true) : x a b = 0 := by
  induction L generalizing m with
  | nil => exact hm a b hab
  | cons t L ih =>
    exact ih (mark m t)
      (eq_zero_of_testBit_mark x m t hm (hL t List.mem_cons_self))
      (fun t' ht' => hL t' (List.mem_cons_of_mem _ ht')) hab

/-- A function of two vertices that is additive on the triangles of the table, vanishes on the
pairs `(0, b)` and vanishes on the pair `(1, 6)` vanishes on all pairs `a < b`. -/
theorem eq_zero_of_additive
    (hx : ∀ i, ∀ u v w : Fin 4, u < v → v < w →
      x (facet i u) (facet i v) + x (facet i v) (facet i w) = x (facet i u) (facet i w))
    (h0 : ∀ b, 0 < b → x 0 b = 0) (h1 : x 1 6 = 0) (a b : Fin 12) (hab : a < b) :
    x a b = 0 := by
  have hL : ∀ t ∈ relations, x t.1 t.2.1 + x t.2.1 t.2.2 = x t.1 t.2.2 := by
    intro t ht
    rw [relations, List.mem_append, List.mem_flatMap] at ht
    rcases ht with ⟨i, -, hi⟩ | ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact hx i 0 1 2 (by decide) (by decide)
      · exact hx i 0 1 3 (by decide) (by decide)
      · exact hx i 0 2 3 (by decide) (by decide)
      · exact hx i 1 2 3 (by decide) (by decide)
    · rw [List.mem_singleton] at ht
      subst ht
      change x 0 1 + x 1 6 = x 0 6
      rw [h0 1 (by decide), h0 6 (by decide), h1, add_zero]
  have hs : ∀ a b, star.testBit (bit a b) = true → x a b = 0 := by
    intro a b h
    obtain ⟨rfl, hb⟩ := testBit_star a b h
    exact h0 b hb
  exact eq_zero_of_testBit_foldl_mark x relations _
    (eq_zero_of_testBit_foldl_mark x relations _
      (eq_zero_of_testBit_foldl_mark x relations _ hs hL) hL) hL a b
    (testBit_mark_star a b hab)

end Propagation

/-- **The first cohomology of the table.** A function `c` of two vertices with values in the
integers modulo three that is additive on the triangles of the table is, on the pairs `a < b`,
a multiple of the table of colours plus the differences of a function `h` of one vertex with
`h 0 = 0`. -/
theorem exists_eq_mul_colour_add (c : Fin 12 → Fin 12 → ZMod 3)
    (hc : ∀ i, ∀ u v w : Fin 4, u < v → v < w →
      c (facet i u) (facet i v) + c (facet i v) (facet i w) = c (facet i u) (facet i w)) :
    ∃ (k : ZMod 3) (h : Fin 12 → ZMod 3), h 0 = 0 ∧
      ∀ a b, a < b → c a b = k * colour a b + h b - h a := by
  obtain ⟨k, hk⟩ : ∃ k : ZMod 3, k = c 0 1 + c 1 6 - c 0 6 := ⟨_, rfl⟩
  obtain ⟨h, h00, hb⟩ : ∃ h : Fin 12 → ZMod 3, h 0 = 0 ∧
      ∀ b : Fin 12, 0 < b → h b = c 0 b - k * colour 0 b :=
    ⟨fun b => if b = 0 then 0 else c 0 b - k * colour 0 b, if_pos rfl, fun b hb => if_neg hb.ne'⟩
  refine ⟨k, h, h00, fun a b hab => ?_⟩
  have key := eq_zero_of_additive (fun a b => c a b - (k * colour a b + h b - h a))
    (fun i u v w huv hvw => by
      linear_combination hc i u v w huv hvw - k * colour_add_colour i u v w huv hvw)
    (fun b hb0 => by
      rw [hb b hb0, h00]
      ring)
    (by
      rw [hb 6 (by decide), hb 1 (by decide)]
      linear_combination (-1 : ZMod 3) * hk - k * colour_loop)
    a b hab
  exact sub_eq_zero.1 key

open TriangulationB FiniteGauge

/-- Any two vertices `a < b` are entries of one row of the table. -/
theorem exists_facet_eq_and_eq {a b : Fin 12} (hab : a < b) :
    ∃ i j k, facet i j = a ∧ facet i k = b := by
  have key : ∀ a b : Fin 12, a < b → (List.finRange 54).any (fun i =>
      (List.finRange 4).any (fun j => facet i j == a) &&
        (List.finRange 4).any (fun k => facet i k == b)) = true := by
    decide +kernel
  obtain ⟨i, -, hi⟩ := List.any_eq_true.1 (key a b hab)
  rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hi
  obtain ⟨⟨j, -, hj⟩, k, -, hk⟩ := hi
  exact ⟨i, j, k, beq_iff_eq.1 hj, beq_iff_eq.1 hk⟩

/-- The edge of the triangulation that joins the vertices `a < b`. -/
def edgeOf (a b : Fin 12) (h : a < b) : triangulation.Simplex 1 :=
  ⟨{a, b}, ⟨Finset.insert_nonempty _ _, by
    obtain ⟨i, j, k, hj, hk⟩ := exists_facet_eq_and_eq h
    refine ⟨i, fun v hv => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ⟨j, hj⟩
    · exact ⟨k, hk.trans (Finset.mem_singleton.1 hv).symm⟩⟩, Finset.card_pair h.ne⟩

/-- The first vertex of the edge from `a` to `b` is `a`, the second is `b`. -/
theorem vertex_edgeOf (a b : Fin 12) (h : a < b) :
    (edgeOf a b h).vertex 0 = a ∧ (edgeOf a b h).vertex 1 = b :=
  (edgeOf a b h).vertex_eq_of_eq_pair h rfl

/-- Every edge of the triangulation is the edge joining its two vertices. -/
theorem eq_edgeOf (t : triangulation.Simplex 1) :
    t = edgeOf (t.vertex 0) (t.vertex 1) (t.vertex.strictMono (by decide)) := by
  refine Subtype.ext ?_
  have h := Finset.image_orderEmbOfFin_univ t.1 t.2.2
  change t.1 = {t.vertex 0, t.vertex 1}
  rw [← h]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The colours of a flat colouring as a function of two vertices with values in the integers
modulo three: the colour of the edge from `a` to `b` for `a < b`, and `0` otherwise. -/
def val (g : triangulation.FlatColouring (Multiplicative (ZMod 3))) (a b : Fin 12) : ZMod 3 :=
  if h : a < b then (g (edgeOf a b h)).toAdd else 0

/-- The colour of an edge in terms of its two vertices. -/
theorem apply_eq_ofAdd_val (g : triangulation.FlatColouring (Multiplicative (ZMod 3)))
    (t : triangulation.Simplex 1) :
    g t = Multiplicative.ofAdd (val g (t.vertex 0) (t.vertex 1)) := by
  rw [val, dif_pos (t.vertex.strictMono (by decide)), ← eq_edgeOf t]
  rfl

/-- The colours of a flat colouring are additive along the triangles of the table. -/
theorem val_add_val (g : triangulation.FlatColouring (Multiplicative (ZMod 3))) (i : Fin 54)
    (u v w : Fin 4) (huv : u < v) (hvw : v < w) :
    val g (facet i u) (facet i v) + val g (facet i v) (facet i w) =
      val g (facet i u) (facet i w) := by
  have h1 : facet i u < facet i v := facet_strictMono i huv
  have h2 : facet i v < facet i w := facet_strictMono i hvw
  let s : triangulation.Simplex 2 := ⟨{facet i u, facet i v, facet i w},
    ⟨Finset.insert_nonempty _ _, i, fun x hx => by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨u, rfl⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨v, rfl⟩
        · exact ⟨w, (Finset.mem_singleton.1 hx).symm⟩⟩,
    Finset.card_eq_three.2 ⟨_, _, _, h1.ne, (h1.trans h2).ne, h2.ne, rfl⟩⟩
  have hmono : StrictMono ![facet i u, facet i v, facet i w] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact h1 | exact h2 | exact h1.trans h2 | exact absurd hab (by decide)
  have hmem : ∀ a, ![facet i u, facet i v, facet i w] a ∈ s.1 := by
    intro a
    change ![facet i u, facet i v, facet i w] a ∈
      ({facet i u, facet i v, facet i w} : Finset (Fin 12))
    fin_cases a <;> simp
  have hv : ∀ a, Simplex.vertex s a = ![facet i u, facet i v, facet i w] a := fun a =>
    (congrFun (Finset.orderEmbOfFin_unique s.2.2 hmem hmono) a).symm
  have hflat := congrArg Multiplicative.toAdd (g.flat s)
  rw [toAdd_mul, apply_eq_ofAdd_val, apply_eq_ofAdd_val, apply_eq_ofAdd_val,
    Simplex.edge_vertex_zero, Simplex.edge_vertex_one, Simplex.edge_vertex_zero,
    Simplex.edge_vertex_one, Simplex.edge_vertex_zero, Simplex.edge_vertex_one, hv 0, hv 1,
    hv 2] at hflat
  exact hflat

/-- The flat colouring given by a function of two vertices that is additive on the triangles of
the table: the edge from `a` to `b`, `a < b`, has the colour `c a b`. -/
def ofVal (c : Fin 12 → Fin 12 → ZMod 3)
    (hc : ∀ i, ∀ u v w : Fin 4, u < v → v < w →
      c (facet i u) (facet i v) + c (facet i v) (facet i w) = c (facet i u) (facet i w)) :
    triangulation.FlatColouring (Multiplicative (ZMod 3)) where
  val e := Multiplicative.ofAdd (c (e.vertex 0) (e.vertex 1))
  property s := by
    beta_reduce
    obtain ⟨i, e, he, hv⟩ := ofFacets.exists_vertex_eq facet_strictMono s
    rw [Simplex.edge_vertex_zero, Simplex.edge_vertex_one, Simplex.edge_vertex_zero,
      Simplex.edge_vertex_one, Simplex.edge_vertex_zero, Simplex.edge_vertex_one, ← ofAdd_add,
      hv 0, hv 1, hv 2, hc i (e 0) (e 1) (e 2) (he (by decide)) (he (by decide))]

/-- The flat colouring `k * colour + δ h`: the multiple by `k` of the table of colours, changed
by the gauge transformation with the function `h` on the vertices. -/
def gauged (k : ZMod 3) (h : Fin 12 → ZMod 3) :
    triangulation.FlatColouring (Multiplicative (ZMod 3)) :=
  ofVal (fun a b => k * colour a b + h b - h a) fun i u v w huv hvw => by
    linear_combination k * colour_add_colour i u v w huv hvw

/-- The colour of an edge for the colouring `k * colour + δ h`. -/
theorem gauged_apply (k : ZMod 3) (h : Fin 12 → ZMod 3) (e : triangulation.Simplex 1) :
    gauged k h e = Multiplicative.ofAdd
      (k * colour (e.vertex 0) (e.vertex 1) + h (e.vertex 1) - h (e.vertex 0)) :=
  rfl

/-- The colour of the edge from `a` to `b` for the colouring `k * colour + δ h`. -/
theorem gauged_edgeOf (k : ZMod 3) (h : Fin 12 → ZMod 3) (a b : Fin 12) (hab : a < b) :
    (gauged k h (edgeOf a b hab)).toAdd = k * colour a b + h b - h a := by
  rw [gauged_apply, (vertex_edgeOf a b hab).1, (vertex_edgeOf a b hab).2]
  rfl

/-- Every flat colouring of the triangulation by the integers modulo three is of the form
`k * colour + δ h` with `h 0 = 0`. -/
theorem exists_eq_gauged (g : triangulation.FlatColouring (Multiplicative (ZMod 3))) :
    ∃ (k : ZMod 3) (h : Fin 12 → ZMod 3), h 0 = 0 ∧ g = gauged k h := by
  obtain ⟨k, h, h0, hval⟩ := exists_eq_mul_colour_add (val g) (val_add_val g)
  refine ⟨k, h, h0, FlatColouring.ext' fun e => ?_⟩
  rw [apply_eq_ofAdd_val, gauged_apply, hval _ _ (e.vertex.strictMono (by decide))]

/-- The pair `(k, h)` with `h 0 = 0` is determined by the colouring `k * colour + δ h`. -/
theorem gauged_injective {k k' : ZMod 3} {h h' : Fin 12 → ZMod 3} (h0 : h 0 = 0)
    (h0' : h' 0 = 0) (heq : gauged k h = gauged k' h') : k = k' ∧ h = h' := by
  have key : ∀ a b : Fin 12, a < b →
      k * colour a b + h b - h a = k' * colour a b + h' b - h' a := fun a b hab => by
    rw [← gauged_edgeOf k h a b hab, ← gauged_edgeOf k' h' a b hab, heq]
  have hk : k = k' := by
    linear_combination key 0 1 (by decide) + key 1 6 (by decide) - key 0 6 (by decide) -
      (k - k') * colour_loop
  refine ⟨hk, funext fun b => ?_⟩
  rcases eq_or_ne b 0 with rfl | hb
  · rw [h0, h0']
  · have := key 0 b (Fin.pos_iff_ne_zero.2 hb)
    rw [hk, h0, h0'] at this
    linear_combination this

/-- The flat colourings of the triangulation by the integers modulo three correspond to the
pairs of a multiple `k` of the table of colours and a function on the vertices `1, …, 11`. -/
noncomputable def flatEquiv :
    ZMod 3 × (Fin 11 → ZMod 3) ≃ triangulation.FlatColouring (Multiplicative (ZMod 3)) :=
  Equiv.ofBijective (fun p => gauged p.1 (Fin.cons 0 p.2))
    ⟨fun p q hpq => by
      obtain ⟨hk, hh⟩ := gauged_injective (Fin.cons_zero _ _) (Fin.cons_zero _ _) hpq
      refine Prod.ext hk (funext fun j => ?_)
      have := congrFun hh j.succ
      rwa [Fin.cons_succ, Fin.cons_succ] at this,
    fun g => by
      obtain ⟨k, h, h0, rfl⟩ := exists_eq_gauged g
      refine ⟨(k, fun j => h j.succ), ?_⟩
      change gauged k (Fin.cons 0 fun j => h j.succ) = gauged k h
      congr 1
      rw [← h0]
      exact Fin.cons_self_tail h⟩

/-- The colouring that corresponds to the pair `(k, h)`. -/
theorem flatEquiv_apply (p : ZMod 3 × (Fin 11 → ZMod 3)) :
    flatEquiv p = gauged p.1 (Fin.cons 0 p.2) :=
  rfl

/-- The triangulation has `3 ^ 12` flat colourings by the integers modulo three. -/
theorem natCard_flatColouring :
    Nat.card (triangulation.FlatColouring (Multiplicative (ZMod 3))) = 3 ^ 12 := by
  rw [← Nat.card_congr flatEquiv, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

/-- The weight of the colouring `k * colour + δ h` for the cocycle does not depend on `h`. -/
theorem prod_cocycle_gauged (k : ZMod 3) (h : Fin 12 → ZMod 3) :
    ∏ s : triangulation.Simplex 3,
        cocycle (gauged k h (s.edge 0 1 (by decide))) (gauged k h (s.edge 1 2 (by decide)))
          (gauged k h (s.edge 2 3 (by decide))) ^ ((orientation.sign s : ℤˣ) : ℤ) =
      ∏ s : triangulation.Simplex 3,
        cocycle (gauged k 0 (s.edge 0 1 (by decide))) (gauged k 0 (s.edge 1 2 (by decide)))
          (gauged k 0 (s.edge 2 3 (by decide))) ^ ((orientation.sign s : ℤˣ) : ℤ) :=
  PrincipalBundleB.prod_cocycle_eq_of_gauge triangulation orientation isMulCocycle₃_cocycle
    (gauged k 0) (gauged k h) (fun i => Multiplicative.ofAdd (h i)) fun e => by
      rw [gauged_apply, gauged_apply, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]
      congr 1
      simp only [Pi.zero_apply]
      ring

/-- The colour of an edge of a tetrahedron of the table for the colouring `k * colour`. -/
theorem gauged_zero_facet_edge (k : ZMod 3) (i : Fin 54) (a b : Fin 4) (h : a < b) :
    gauged k 0 ((ofFacets.facet facet_strictMono i).edge a b h) =
      Multiplicative.ofAdd (k * colour (facet i a) (facet i b)) := by
  rw [gauged_apply, Simplex.edge_vertex_zero, Simplex.edge_vertex_one, ofFacets.facet_vertex,
    ofFacets.facet_vertex]
  simp

/-- The exponents of the cocycle at the multiples by `k` of the colours of the tetrahedra,
counted with the signs, add up to `0` for `k = 0` and to `1` for `k = 1` and `k = 2`. -/
theorem sum_sign_smul_exponent_mul : ∀ k : ZMod 3,
    ∑ i, ((sign i : ℤˣ) : ℤ) • exponent (k * colour (facet i 0) (facet i 1))
      (k * colour (facet i 1) (facet i 2)) (k * colour (facet i 2) (facet i 3)) =
      if k = 0 then 0 else 1 := by
  decide +kernel

/-- The weight of the colouring `k * colour` for the cocycle is `1` for `k = 0` and the third
root of unity `exp (2 * π * I / 3)` for `k = 1` and `k = 2`. -/
theorem prod_cocycle_gauged_zero (k : ZMod 3) :
    ∏ s : triangulation.Simplex 3,
        cocycle (gauged k 0 (s.edge 0 1 (by decide))) (gauged k 0 (s.edge 1 2 (by decide)))
          (gauged k 0 (s.edge 2 3 (by decide))) ^ ((orientation.sign s : ℤˣ) : ℤ) =
      ZMod.toCircle (if k = 0 then 0 else 1 : ZMod 3) := by
  have key : ∀ f : Fin 54 → ZMod 3, ZMod.toCircle (∑ i, f i) = ∏ i, ZMod.toCircle (f i) := by
    intro f
    have h := map_prod (ZMod.toCircle (N := 3)).toMonoidHom (fun i => Multiplicative.ofAdd (f i))
      Finset.univ
    rwa [← ofAdd_sum] at h
  rw [← (ofFacets.facetEquiv facet_strictMono facet_injective).prod_comp,
    ← sum_sign_smul_exponent_mul k, key]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [AddChar.map_zsmul_eq_zpow, ofFacets.facetEquiv_apply, gauged_zero_facet_edge,
    gauged_zero_facet_edge, gauged_zero_facet_edge]
  exact congrArg (fun u : ℤˣ => cocycle _ _ _ ^ (u : ℤ))
    (ofFacets.orientation_sign facet_strictMono facet_injective sign sum_sign_eq_zero i)

/-- **The Dijkgraaf–Witten state sum of the triangulated lens space** for the cocycle of the
cyclic group of order three is `(1 + 2 ζ) / 3`, where `ζ = exp (2 * π * I / 3)`: the trivial
colourings have the weight `1`, the others the weight `ζ`. -/
theorem dijkgraafWitten_cocycle :
    triangulation.dijkgraafWitten orientation cocycle =
      (1 + 2 * ((ZMod.toCircle (1 : ZMod 3) : Circle) : ℂ)) / 3 := by
  have hw : ∀ p : ZMod 3 × (Fin 11 → ZMod 3),
      ((∏ᶠ s : triangulation.Simplex 3,
        cocycle (flatEquiv p (s.edge 0 1 (by decide))) (flatEquiv p (s.edge 1 2 (by decide)))
          (flatEquiv p (s.edge 2 3 (by decide))) ^ ((orientation.sign s : ℤˣ) : ℤ) : Circle) : ℂ) =
        ((ZMod.toCircle (if p.1 = 0 then 0 else 1 : ZMod 3) : Circle) : ℂ) := fun p => by
    rw [finprod_eq_prod_of_fintype, flatEquiv_apply, prod_cocycle_gauged,
      prod_cocycle_gauged_zero]
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have hsum : ∑ k : ZMod 3, ((ZMod.toCircle (if k = 0 then 0 else 1 : ZMod 3) : Circle) : ℂ) =
      1 + 2 * ((ZMod.toCircle (1 : ZMod 3) : Circle) : ℂ) := by
    have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      if_pos rfl, if_neg (by decide), if_neg (by decide), AddChar.map_zero_eq_one,
      Circle.coe_one]
    ring
  rw [TriangulationB.dijkgraafWitten, ← finsum_comp_equiv flatEquiv, finsum_eq_sum_of_fintype,
    Finset.sum_congr rfl fun p _ => hw p, Fintype.sum_prod_type, hcard]
  have hconst : ∀ k : ZMod 3, ∑ _h : Fin 11 → ZMod 3,
      ((ZMod.toCircle (if k = 0 then 0 else 1 : ZMod 3) : Circle) : ℂ) =
        3 ^ 11 * ((ZMod.toCircle (if k = 0 then 0 else 1 : ZMod 3) : Circle) : ℂ) := fun k => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  rw [Finset.sum_congr rfl fun k _ => hconst k, ← Finset.mul_sum, hsum]
  change ((3 : ℕ) : ℂ)⁻¹ ^ 12 * _ = _
  norm_num
  ring

/-- The third root of unity `ZMod.toCircle 1` is `-1 / 2 + (√3 / 2) * I`. -/
theorem coe_toCircle_one_eq :
    ((ZMod.toCircle (1 : ZMod 3) : Circle) : ℂ) =
      -1 / 2 + ((Real.sqrt 3 : ℝ) : ℂ) / 2 * Complex.I := by
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [coe_toCircle_one, show 2 * (Real.pi : ℂ) * Complex.I / 3 =
    ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  push_cast
  ring

/-- The Dijkgraaf–Witten state sum of the triangulated lens space for the cocycle of the cyclic
group of order three is the complex number `i / √3`. -/
theorem dijkgraafWitten_cocycle_eq_I_div_sqrt :
    triangulation.dijkgraafWitten orientation cocycle = Complex.I / (Real.sqrt 3 : ℝ) := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h] at h3
    norm_num at h3
  rw [dijkgraafWitten_cocycle, coe_toCircle_one_eq, eq_div_iff hne]
  linear_combination (Complex.I / 3) * h3

/-- The Dijkgraaf–Witten state sum of the triangulated lens space for the trivial cocycle of the
cyclic group of order three is `1`. -/
theorem dijkgraafWitten_one :
    triangulation.dijkgraafWitten orientation
      (1 : Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Multiplicative (ZMod 3) → Circle) =
        1 := by
  have hcard : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  rw [TriangulationB.dijkgraafWitten_one_eq_card, natCard_flatColouring, hcard]
  change ((3 : ℕ) : ℂ)⁻¹ ^ 12 * _ = _
  norm_num

end LensThreeOne
