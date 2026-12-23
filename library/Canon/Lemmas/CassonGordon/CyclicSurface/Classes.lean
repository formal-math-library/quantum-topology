/-
The first cohomology of the triangulated Fermat surface from values on the edges.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Stars

/-!
# The first cohomology of the Fermat surface

A class of degree one has primitives on the stars of each colour; their differences are numbers
on the edges, adding up on every triangle.  These numbers determine the class, and every such
assignment occurs.  The defect `D (a, b) = e₁₂ (b, c) - e₁₂ (b, c + 1)`, `c = -a - b`, of the
numbers has vanishing sums in both variables and determines the class, so the classes are the
image of a linear map of the functions of `(a, b)`.

## Main results

* `Knot.CassonGordon.CyclicSurface.exists_edgeData`, `exists_class`: classes and their numbers.
* `Knot.CassonGordon.CyclicSurface.eq_of_edgeData`: the numbers determine the class.
* `Knot.CassonGordon.CyclicSurface.classOf`, `surjective_classOf`: the surjection.
-/

open Set Function AlgebraicTopology

noncomputable section

namespace Knot.CassonGordon.CyclicSurface

variable {N : ℕ}

/-- Numbers on the edges of the three kinds. -/
abbrev EdgeData (N : ℕ) : Type := Fin 3 → ZMod N → ZMod N → ℚ

/-- The numbers add up on every triangle. -/
def IsEdgeCocycle (e : EdgeData N) : Prop :=
  ∀ t : Triangle N, e 0 (t.vertex 0) (t.vertex 1) + e 1 (t.vertex 1) (t.vertex 2) =
    e 2 (t.vertex 0) (t.vertex 2)

/-- The locally constant cochain with the given numbers on the stars of the edges of kind `k`. -/
def edgeCochain [NeZero N] (k : Fin 3) (e : EdgeData N) : singularCochain (CyclicSurface N) ℚ 0 :=
  pieceCochain (edgeStar k) fun q => e k q.1 q.2

/-- The value of an edge cochain. -/
theorem edgeCochain_apply [NeZero N] (k : Fin 3) (e : EdgeData N) {q : ZMod N × ZMod N}
    {p : CyclicSurface N} (hp : p ∈ edgeStar k q) :
    edgeCochain k e (SingularSimplex.vertexAt p) = e k q.1 q.2 :=
  pieceCochain_apply (pairwise_disjoint_edgeStar k) _ hp

/-- An edge cochain is closed on the stars of its edges. -/
theorem isVanishingOn_coboundary_edgeCochain [NeZero N] (k : Fin 3) (e : EdgeData N) :
    IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ 0 (edgeCochain k e)) (edgeSet k) :=
  edgeSet_eq (N := N) k ▸ isVanishingOn_coboundary_pieceCochain (isOpen_edgeStar k)
    (pairwise_disjoint_edgeStar k) _

/-- The class `x` has primitives on the colours whose differences are the numbers `e`. -/
def HasEdgeData [NeZero N] (x : singularCohomologyB ℚ (CyclicSurface N) ℚ 1) (e : EdgeData N) :
    Prop :=
  ∃ (φ : singularCocyclesB ℚ (CyclicSurface N) ℚ 1)
    (f : Fin 3 → singularCochain (CyclicSurface N) ℚ 0),
    Submodule.Quotient.mk φ = x ∧
      (∀ k, IsVanishingOn (φ.1 - singularCoboundary ℚ (CyclicSurface N) ℚ 0 (f k))
        (colourSet k)) ∧
      ∀ k, IsVanishingOn (f (fstColour k) - f (sndColour k) - edgeCochain k e) (edgeSet k)

variable [NeZero N]

/-- Numbers of the sum. -/
theorem HasEdgeData.add {x y : singularCohomologyB ℚ (CyclicSurface N) ℚ 1} {e e' : EdgeData N}
    (h : HasEdgeData x e) (h' : HasEdgeData y e') : HasEdgeData (x + y) (e + e') := by
  obtain ⟨φ, f, rfl, h1, h2⟩ := h
  obtain ⟨ψ, g, rfl, h1', h2'⟩ := h'
  refine ⟨φ + ψ, f + g, rfl, fun k => ?_, fun k => ?_⟩
  · have := (h1 k).add (h1' k)
    rw [Submodule.coe_add, Pi.add_apply, map_add]
    convert this using 1
    abel
  · have := (h2 k).add (h2' k)
    have he : edgeCochain k (e + e') = edgeCochain k e + edgeCochain k e' := by
      funext τ
      simp only [edgeCochain, pieceCochain, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
    rw [he, Pi.add_apply, Pi.add_apply]
    convert this using 1
    abel

/-- Numbers of a multiple. -/
theorem HasEdgeData.smul {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 1} {e : EdgeData N}
    (c : ℚ) (h : HasEdgeData x e) : HasEdgeData (c • x) (c • e) := by
  obtain ⟨φ, f, rfl, h1, h2⟩ := h
  refine ⟨c • φ, c • f, rfl, fun k => ?_, fun k => ?_⟩
  · rw [Submodule.coe_smul, Pi.smul_apply, map_smul, ← smul_sub]
    exact (h1 k).smul c
  · have he : edgeCochain k (c • e) = c • edgeCochain k e := by
      funext τ
      simp only [edgeCochain, pieceCochain, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
    rw [he, Pi.smul_apply, Pi.smul_apply, ← smul_sub, ← smul_sub]
    exact (h2 k).smul c

/-- The numbers of a class add up on every triangle. -/
theorem HasEdgeData.isEdgeCocycle {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 1}
    {e : EdgeData N} (h : HasEdgeData x e) : IsEdgeCocycle e := by
  obtain ⟨φ, f, -, -, h2⟩ := h
  intro t
  have hp := faceCentre_mem Finset.univ Finset.univ_nonempty t
  set p := faceCentre Finset.univ Finset.univ_nonempty t
  have hm : ∀ k, p ∈ edgeStar k (t.vertex (fstColour k), t.vertex (sndColour k)) := fun k =>
    ⟨mem_iInter₂.1 hp _ (Finset.mem_univ _), mem_iInter₂.1 hp _ (Finset.mem_univ _)⟩
  have hv : ∀ k, f (fstColour k) (SingularSimplex.vertexAt p) -
      f (sndColour k) (SingularSimplex.vertexAt p) =
        e k (t.vertex (fstColour k)) (t.vertex (sndColour k)) := fun k => by
    have := isVanishingOn_zero_iff.1 (h2 k) p (edgeSet_eq (N := N) k ▸ mem_iUnion.2 ⟨_, hm k⟩)
    rw [Pi.sub_apply, Pi.sub_apply, edgeCochain_apply k e (hm k), sub_eq_zero] at this
    exact this
  have h0 := hv 0
  have h1 := hv 1
  have h2' := hv 2
  simp only [fstColour, sndColour, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2'
  linarith

/-- **Every class has numbers on the edges.** -/
theorem exists_edgeData (x : singularCohomologyB ℚ (CyclicSurface N) ℚ 1) :
    ∃ e, HasEdgeData x e := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  have hd : ∀ S : Set (CyclicSurface N),
      IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ 1 φ.1) S := fun S =>
    (mem_singularCocycles_iff.1 φ.2).symm ▸ isVanishingOn_zero _ _
  have hf : ∀ k, ∃ f, IsVanishingOn (φ.1 - singularCoboundary ℚ (CyclicSurface N) ℚ 0 f)
      (colourSet k) := fun k =>
    exists_primitive_iUnion (isOpen_star k) (fun _ _ h => disjoint_star k h) (hd _) fun x => by
      obtain ⟨t, ht⟩ := exists_star_eq_face k x
      rw [ht]
      exact exists_primitive_face _ (Finset.singleton_nonempty k) t (hd _)
  choose f hf using hf
  choose t ht₁ ht₂ using exists_vertex_eq (N := N)
  refine ⟨fun k a b => (f (fstColour k) - f (sndColour k)) (SingularSimplex.vertexAt
    (faceCentre {fstColour k, sndColour k} (Finset.insert_nonempty _ _) (t k (a, b)))),
    φ, f, rfl, hf, fun k => ?_⟩
  rw [isVanishingOn_zero_iff, edgeSet_eq]
  intro p hp
  obtain ⟨q, hq⟩ := mem_iUnion.1 hp
  rw [Pi.sub_apply, edgeCochain_apply k _ hq, sub_eq_zero]
  rw [edgeStar_eq_face (ht₁ k q) (ht₂ k q)] at hq
  refine eq_centre_of_mem_face _ _ _ ?_ hq
  rw [← edgeStar_eq_face (ht₁ k q) (ht₂ k q)]
  have := ((hf (sndColour k)).mono (fun z hz => mem_iUnion.2 ⟨_, hz.2⟩ :
      edgeStar k q ⊆ colourSet (sndColour k))).sub
    ((hf (fstColour k)).mono (fun z hz => mem_iUnion.2 ⟨_, hz.1⟩))
  rwa [sub_sub_sub_cancel_left, ← map_sub] at this

/-- **The numbers determine the class**: numbers which are differences of numbers at the vertices
belong to the zero class. -/
theorem eq_zero_of_edgeData {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 1} {e : EdgeData N}
    (h : HasEdgeData x e) (u : Fin 3 → ZMod N → ℚ)
    (he : ∀ k a b, e k a b = u (fstColour k) a - u (sndColour k) b) : x = 0 := by
  obtain ⟨φ, f, rfl, h1, h2⟩ := h
  let w : Fin 3 → singularCochain (CyclicSurface N) ℚ 0 := fun k => pieceCochain (star k) (u k)
  have hw : ∀ k, IsVanishingOn (φ.1 - singularCoboundary ℚ (CyclicSurface N) ℚ 0 (f k - w k))
      (colourSet k) := fun k => by
    have := (h1 k).add (isVanishingOn_coboundary_pieceCochain (isOpen_star k)
      (fun _ _ h => disjoint_star k h) (u k))
    rw [map_sub]
    convert this using 1
    abel
  have hdiff : ∀ k, IsVanishingOn (f (fstColour k) - w (fstColour k) -
      (f (sndColour k) - w (sndColour k))) (edgeSet k) := fun k => by
    rw [isVanishingOn_zero_iff, edgeSet_eq]
    intro p hp
    obtain ⟨q, hq⟩ := mem_iUnion.1 hp
    have := isVanishingOn_zero_iff.1 (h2 k) p (edgeSet_eq (N := N) k ▸ hp)
    simp only [Pi.sub_apply, edgeCochain_apply k e hq, he] at this
    simp only [Pi.sub_apply, w]
    rw [pieceCochain_apply (fun _ _ h => disjoint_star _ h) _ hq.1,
      pieceCochain_apply (fun _ _ h => disjoint_star _ h) _ hq.2]
    linarith
  obtain ⟨c, hc⟩ := exists_primitive_cover_one (isOpen_colourSet 0) (isOpen_colourSet 1)
    (isOpen_colourSet 2) colourSet_union (mem_singularCocycles_iff.1 φ.2) (hw 0) (hw 1) (hw 2)
    (hdiff 0) (hdiff 2) (hdiff 1)
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨c, hc⟩)

/-- Two classes with the same numbers are equal. -/
theorem eq_of_edgeData {x y : singularCohomologyB ℚ (CyclicSurface N) ℚ 1} {e : EdgeData N}
    (h : HasEdgeData x e) (h' : HasEdgeData y e) : x = y := by
  have := eq_zero_of_edgeData (h.add (h'.smul (-1))) 0 fun k a b => by simp
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at this

open Classical in
/-- **Every assignment adding up on the triangles is that of a class.** -/
theorem exists_class {e : EdgeData N} (he : IsEdgeCocycle e) : ∃ x, HasEdgeData x e := by
  let E : Fin 3 → singularCochain (CyclicSurface N) ℚ 0 := fun k => edgeCochain k e
  let f₁ : singularCochain (CyclicSurface N) ℚ 0 := -E 0
  let f₂ : singularCochain (CyclicSurface N) ℚ 0 := fun τ =>
    if SingularSimplex.toMap τ default ∈ colourSet 0 then -E 2 τ else f₁ τ - E 1 τ
  let f : Fin 3 → singularCochain (CyclicSurface N) ℚ 0 := ![0, f₁, f₂]
  have hat : ∀ p : CyclicSurface N,
      SingularSimplex.toMap (SingularSimplex.vertexAt p) default = p := fun p => by
    rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
    rfl
  have hdiff : ∀ k, IsVanishingOn (f (fstColour k) - f (sndColour k) - E k) (edgeSet k) := by
    intro k
    rw [isVanishingOn_zero_iff]
    intro p hp
    fin_cases k
    · simp [f, f₁, fstColour, sndColour]
    · obtain ⟨h1, h2⟩ := hp
      by_cases h0 : p ∈ colourSet 0
      · obtain ⟨t, ht⟩ := mem_iUnion.1 (tripleSet_eq (N := N) ▸
          (show p ∈ tripleSet from ⟨⟨h0, h1⟩, h2⟩))
        have hm : ∀ i j : Fin 3, p ∈ star i (t.vertex i) ∩ star j (t.vertex j) := fun i j =>
          ⟨mem_iInter₂.1 ht i (Finset.mem_univ _), mem_iInter₂.1 ht j (Finset.mem_univ _)⟩
        have e0 := edgeCochain_apply 0 e (q := (t.vertex 0, t.vertex 1)) (hm 0 1)
        have e1 := edgeCochain_apply 1 e (q := (t.vertex 1, t.vertex 2)) (hm 1 2)
        have e2 := edgeCochain_apply 2 e (q := (t.vertex 0, t.vertex 2)) (hm 0 2)
        simp [f, f₁, f₂, E, fstColour, sndColour, hat, h0, e0, e1, e2]
        linarith [he t]
      · simp [f, f₁, f₂, fstColour, sndColour, hat, h0]
    · simp [f, f₁, f₂, fstColour, sndColour, hat, show p ∈ colourSet 0 from hp.1]
  have hagree : ∀ k, IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ 0 (f (fstColour k)) -
      singularCoboundary ℚ (CyclicSurface N) ℚ 0 (f (sndColour k))) (edgeSet k) := fun k => by
    have := ((hdiff k).singularCoboundary ℚ).add (isVanishingOn_coboundary_edgeCochain k e)
    simpa [E, map_sub] using this
  -- glue the coboundaries of the primitives to a cocycle
  let δf : Fin 3 → singularCochain (CyclicSurface N) ℚ 1 := fun k =>
    singularCoboundary ℚ (CyclicSurface N) ℚ 0 (f k)
  have hclosed : ∀ k S, IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ 1 (δf k)) S :=
    fun k S => by rw [singularCoboundary_sq_apply]; exact isVanishingOn_zero _ _
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := exists_closed_union (a := δf 0) (b := δf 1)
    (isOpen_colourSet 0) (isOpen_colourSet 1) (hclosed 0 _) (hclosed 1 _) (hagree 0)
  have hW : IsVanishingOn (Ψ - δf 2) ((colourSet 0 ∪ colourSet 1) ∩ colourSet 2) := by
    rw [union_inter_distrib_right]
    have h02 : IsVanishingOn (Ψ - δf 2) (colourSet 0 ∩ colourSet 2) := by
      simpa [δf, fstColour, sndColour] using (hΨ0.mono inter_subset_left).add (hagree 2)
    have h12 : IsVanishingOn (Ψ - δf 2) (colourSet 1 ∩ colourSet 2) := by
      simpa [δf, fstColour, sndColour] using (hΨ1.mono inter_subset_left).add (hagree 1)
    obtain ⟨ζ, hζ, hζ', h⟩ := exists_isVanishingOn_sub_coboundary_union (R := ℚ)
      ((isOpen_colourSet 0).inter (isOpen_colourSet 2))
      ((isOpen_colourSet 1).inter (isOpen_colourSet 2)) _ h02 h12 (by
        rw [← union_inter_distrib_right, map_sub]
        exact (hΨ.mono inter_subset_left).sub (hclosed 2 _))
    have hζu : IsVanishingOn ζ
        (colourSet 0 ∩ colourSet 2 ∪ colourSet 1 ∩ colourSet 2) := by
      rw [isVanishingOn_zero_iff] at hζ hζ' ⊢
      rintro p (hp | hp)
      exacts [hζ p hp, hζ' p hp]
    simpa using h.add (hζu.singularCoboundary ℚ)
  obtain ⟨Φ, hΦ, hΦU, hΦ2⟩ := exists_closed_union (a := Ψ) (b := δf 2)
    ((isOpen_colourSet 0).union (isOpen_colourSet 1)) (isOpen_colourSet 2) hΨ (hclosed 2 _) hW
  rw [colourSet_union, isVanishingOn_univ_iff] at hΦ
  refine ⟨Submodule.Quotient.mk ⟨Φ, mem_singularCocycles_iff.2 hΦ⟩, _, f, rfl, fun k => ?_,
    hdiff⟩
  fin_cases k
  · simpa [δf] using (hΦU.mono subset_union_left).add hΨ0
  · simpa [δf] using (hΦU.mono subset_union_right).add hΨ1
  · exact hΦ2

/-- The defect of numbers on the edges. -/
def defect : EdgeData N →ₗ[ℚ] (ZMod N × ZMod N → ℚ) where
  toFun e q := e 1 q.2 (-q.1 - q.2) - e 1 q.2 (-q.1 - q.2 + 1)
  map_add' e e' := funext fun q => by simp; ring
  map_smul' c e := funext fun q => by simp; ring

/-- Minus the sum of the values at `0, …, n - 1`. -/
def cumulative : (ZMod N → ℚ) →ₗ[ℚ] (ZMod N → ℚ) where
  toFun g n := -∑ m ∈ Finset.range n.val, g (m : ZMod N)
  map_add' g g' := funext fun n => by simp [Finset.sum_add_distrib]; ring
  map_smul' c g := funext fun n => by simp [Finset.mul_sum]

/-- The differences of the cumulative sums give a function of sum zero back. -/
theorem cumulative_sub_cumulative [Fact (1 < N)] {g : ZMod N → ℚ} (hg : ∑ x, g x = 0)
    (n : ZMod N) : cumulative g n - cumulative g (n + 1) = g n := by
  show -∑ m ∈ Finset.range n.val, g (m : ZMod N) -
    -∑ m ∈ Finset.range (n + 1).val, g (m : ZMod N) = g n
  rw [ZMod.val_add, ZMod.val_one]
  by_cases h : n.val + 1 < N
  · rw [Nat.mod_eq_of_lt h, Finset.sum_range_succ, ZMod.natCast_zmod_val]
    ring
  · have h1 : n.val + 1 = N := le_antisymm (ZMod.val_lt n) (not_lt.1 h)
    have hsum : ∑ m ∈ Finset.range N, g (m : ZMod N) = ∑ x, g x :=
      Finset.sum_nbij' (fun m => (m : ZMod N)) ZMod.val (fun m _ => Finset.mem_univ _)
        (fun x _ => Finset.mem_range.2 (ZMod.val_lt x))
        (fun m hm => ZMod.val_cast_of_lt (Finset.mem_range.1 hm))
        (fun x _ => ZMod.natCast_zmod_val x) fun m _ => rfl
    have h2 := Finset.sum_range_succ (fun m => g (m : ZMod N)) n.val
    rw [ZMod.natCast_zmod_val] at h2
    rw [h1, hsum, hg] at h2
    rw [h1, Nat.mod_self, Finset.range_zero, Finset.sum_empty]
    linarith

/-- Numbers on the edges with a given defect. -/
def ofDefect : (ZMod N × ZMod N → ℚ) →ₗ[ℚ] EdgeData N where
  toFun D := ![fun a b => cumulative (fun m => D (a, -a - m)) (-a - b) -
      cumulative (fun m => D (-b - m, b)) (-a - b),
    fun b c => cumulative (fun m => D (-b - m, b)) c,
    fun a c => cumulative (fun m => D (a, -a - m)) c]
  map_add' D D' := funext fun k => funext fun a => funext fun b => by
    fin_cases k <;> simp [cumulative, Finset.sum_add_distrib] <;> ring
  map_smul' c D := funext fun k => funext fun a => funext fun b => by
    fin_cases k <;> simp [cumulative, ← Finset.mul_sum] <;> ring

/-- The projection to the functions with vanishing sums in both variables. -/
def centred : (ZMod N × ZMod N → ℚ) →ₗ[ℚ] (ZMod N × ZMod N → ℚ) where
  toFun D q := D q - (∑ y, D (q.1, y)) / N - (∑ x, D (x, q.2)) / N + (∑ z, D z) / (N : ℚ) ^ 2
  map_add' D D' := funext fun q => by simp [Finset.sum_add_distrib]; ring
  map_smul' c D := funext fun q => by simp [← Finset.mul_sum]; ring

/-- Both sums of a centred function vanish. -/
theorem sum_centred (D : ZMod N × ZMod N → ℚ) (a : ZMod N) :
    ∑ b, centred D (a, b) = 0 ∧ ∑ b, centred D (b, a) = 0 := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 := Fintype.sum_prod_type D
  have h2 := Fintype.sum_prod_type_right D
  simp only [centred, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    ← Finset.sum_div, ← h1, ← h2]
  constructor <;> field_simp <;> ring

/-- A function whose two sums vanish is centred. -/
theorem centred_eq_self {D : ZMod N × ZMod N → ℚ} (h : ∀ a, ∑ b, D (a, b) = 0)
    (h' : ∀ b, ∑ a, D (a, b) = 0) : centred D = D := by
  funext q
  simp [centred, h, h', Fintype.sum_prod_type D]

variable [Fact (1 < N)]

/-- The numbers with a centred defect add up on the triangles. -/
theorem isEdgeCocycle_ofDefect {D : ZMod N × ZMod N → ℚ} (h : ∀ a, ∑ b, D (a, b) = 0)
    (h' : ∀ b, ∑ a, D (a, b) = 0) : IsEdgeCocycle (ofDefect D) := by
  rintro ⟨⟨a, b⟩, l⟩
  cases l
  · simp [ofDefect, Triangle.vertex, Triangle.level]
  · have hr : ∑ m, D (a, -a - m) = 0 := by
      rw [← h a]
      exact Equiv.sum_comp (Equiv.subLeft (-a)) fun y => D (a, y)
    have hq : ∑ m, D (-b - m, b) = 0 := by
      rw [← h' b]
      exact Equiv.sum_comp (Equiv.subLeft (-b)) fun y => D (y, b)
    have e1 := cumulative_sub_cumulative hr (-a - b)
    have e2 := cumulative_sub_cumulative hq (-a - b)
    have hc : (1 : ZMod N) - a - b = -a - b + 1 := by ring
    simp only [sub_sub_cancel] at e1 e2
    simp only [ofDefect, LinearMap.coe_mk, AddHom.coe_mk, Triangle.vertex, Triangle.level,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Bool.cond_true, hc]
    ring_nf at e1 e2 ⊢
    linarith

/-- The centred defect gives a class. -/
theorem exists_class_centred (D : ZMod N × ZMod N → ℚ) :
    ∃ x : singularCohomologyB ℚ (CyclicSurface N) ℚ 1, HasEdgeData x (ofDefect (centred D)) :=
  exists_class (isEdgeCocycle_ofDefect (fun a => (sum_centred D a).1)
    fun b => (sum_centred D b).2)

/-- **The class with the given centred defect.** -/
def classOf : (ZMod N × ZMod N → ℚ) →ₗ[ℚ] singularCohomologyB ℚ (CyclicSurface N) ℚ 1 where
  toFun D := (exists_class_centred D).choose
  map_add' D D' := eq_of_edgeData (exists_class_centred (D + D')).choose_spec (by
    rw [map_add, map_add]
    exact (exists_class_centred D).choose_spec.add (exists_class_centred D').choose_spec)
  map_smul' c D := eq_of_edgeData (exists_class_centred (c • D)).choose_spec (by
    rw [map_smul, map_smul]
    exact (exists_class_centred D).choose_spec.smul c)

/-- The numbers of the class with the given defect. -/
theorem hasEdgeData_classOf (D : ZMod N × ZMod N → ℚ) :
    HasEdgeData (classOf D) (ofDefect (centred D)) :=
  (exists_class_centred D).choose_spec

/-- **Every class comes from its defect.** -/
theorem eq_classOf_defect {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 1} {e : EdgeData N}
    (h : HasEdgeData x e) : x = classOf (defect e) := by
  have he := h.isEdgeCocycle
  have hf : ∀ a b, e 0 a b + e 1 b (-a - b) = e 2 a (-a - b) := fun a b => by
    have := he ((a, b), false)
    simpa [Triangle.vertex, Triangle.level] using this
  have ht : ∀ a b, e 0 a b + e 1 b (-a - b + 1) = e 2 a (-a - b + 1) := fun a b => by
    have := he ((a, b), true)
    simp only [Triangle.vertex, Triangle.level, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Bool.cond_true] at this
    rwa [show (1 : ZMod N) - a - b = -a - b + 1 by ring] at this
  have hD1 : ∀ a, ∑ b, defect e (a, b) = 0 := fun a => by
    have hr : ∀ b, defect e (a, b) = e 2 a (-a - b) - e 2 a (-a - b + 1) := fun b => by
      show e 1 b (-a - b) - e 1 b (-a - b + 1) = _
      linarith [hf a b, ht a b]
    simp only [hr, Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      fun b => e 2 a (-a - b + 1)]
    exact sub_eq_zero.2 (Finset.sum_congr rfl fun b _ => by simp; ring_nf)
  have hD2 : ∀ b, ∑ a, defect e (a, b) = 0 := fun b => by
    simp only [defect, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib]
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      fun a => e 1 b (-a - b + 1)]
    exact sub_eq_zero.2 (Finset.sum_congr rfl fun a _ => by simp; ring_nf)
  have hc := hasEdgeData_classOf (defect e)
  rw [centred_eq_self hD1 hD2] at hc
  set e' := ofDefect (defect e) with he'
  set d := e - e' with hd
  have hz : IsEdgeCocycle d := fun t => by
    have h1 := he t
    have h2 := hc.isEdgeCocycle t
    simp only [hd, Pi.sub_apply]
    linarith
  -- numbers with zero defect are differences of numbers at the vertices
  have hd1 : ∀ b c, d 1 b c = d 1 b (c + 1) := fun b c => by
    have h1 : cumulative (fun m => defect e (-b - m, b)) c -
        cumulative (fun m => defect e (-b - m, b)) (c + 1) = defect e (-b - c, b) :=
      cumulative_sub_cumulative (by
        rw [← hD2 b]
        exact Equiv.sum_comp (Equiv.subLeft (-b)) fun y => defect e (y, b)) c
    have h2 : defect e (-b - c, b) = e 1 b c - e 1 b (c + 1) := by
      simp [defect]
    simp only [hd, he', Pi.sub_apply, ofDefect, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith
  have hd1' : ∀ b c, d 1 b c = d 1 b 0 := fun b c => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod N) = c := ⟨c.val, ZMod.natCast_zmod_val c⟩
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← hd1, ih]
  have hd2' : ∀ a c, d 2 a c = d 2 a (c + 1) := fun a c => by
    have h1 := hz ((a, -a - c), false)
    have h2 := hz ((a, -a - c), true)
    simp only [Triangle.vertex, Triangle.level, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Bool.cond_false, Bool.cond_true,
      hd1'] at h1 h2
    ring_nf at h1 h2 ⊢
    linarith
  have hd2'' : ∀ a c, d 2 a c = d 2 a 0 := fun a c => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod N) = c := ⟨c.val, ZMod.natCast_zmod_val c⟩
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← hd2', ih]
  have h0 := eq_zero_of_edgeData (h.add (hc.smul (-1)))
    ![fun a => d 2 a 0, fun b => d 1 b 0, 0] fun k a b => by
      have hsub : (e + (-1 : ℚ) • e') = d := by rw [hd, neg_one_smul, sub_eq_add_neg]
      rw [hsub]
      fin_cases k
      · have := hz ((a, b), false)
        simp only [Triangle.vertex, Triangle.level, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Bool.cond_false, hd1',
          hd2''] at this
        simp [fstColour, sndColour]
        linarith
      · simp [fstColour, sndColour, hd1']
      · simp [fstColour, sndColour, hd2'']
  rwa [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at h0

/-- **The classes of the defects span.** -/
theorem surjective_classOf : Surjective (classOf (N := N)) := fun x => by
  obtain ⟨e, he⟩ := exists_edgeData x
  exact ⟨_, (eq_classOf_defect he).symm⟩

end Knot.CassonGordon.CyclicSurface
