import Canon.Lemmas.FareySet.AdjacencyKernel

/-!
# The kernel of the adjacency matrix of a surface with boundary arcs

The kernel of the adjacency matrix of an ideal triangulation consists of combinations of the
vectors of numbers of ends of the edges at the punctures and marked points, also where the surface
has boundary arcs.  A combination lies in the kernel exactly when it gives the same coefficient to
the two ends of every boundary arc.  So the vector of a puncture lies there, and of the vectors of
the marked points of one boundary component only the sum; and the combinations in the kernel are
the same for all triangulations of the surface.

## Main results

* `FareySet.IdealTriangulation.exists_add_of_sum_adjacency_mul`: the kernel.
* `FareySet.IdealTriangulation.sum_adjacency_mul_of_boundary`: the row of a boundary arc.
* `FareySet.IdealTriangulation.sum_cuspEndCount_mul_adjacency_eq_zero_iff`: the combinations in
  the kernel.
-/

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}

/-- A lift of an edge is a side of a lifted face. -/
theorem exists_isCorner_of_label {a b : C} {i : ι} (h : T.label s(a, b) = some i) :
    ∃ z, IsCorner T.label a b z ∨ IsCorner T.label b a z := by
  have hab : T.IsEdge s(a, b) := T.isEdge_of_label_eq_some h
  have hba : T.IsEdge s(b, a) := T.isEdge_comm.mp hab
  obtain ⟨c, hca, hcb⟩ : ∃ c, a ≠ c ∧ b ≠ c := by
    obtain ⟨x, y, z, hxy, hyz, hxz⟩ := T.exists_three
    by_contra! hcon
    rcases eq_or_ne a x with rfl | hx
    · exact hyz ((hcon y hxy).symm.trans (hcon z hxz))
    · rcases eq_or_ne a y with rfl | hy
      · exact hxz ((hcon x hx).symm.trans (hcon z hyz))
      · exact hxy ((hcon x hx).symm.trans (hcon y hy))
  rcases sbtw_or_sbtw hab.ne hca hcb with hc | hc
  · obtain ⟨z, hz, e1, e2⟩ := T.exists_face hba hc.cyclic_left
    exact ⟨z, Or.inl ⟨hz.cyclic_right, hab, e1, e2⟩⟩
  · obtain ⟨z, hz, e1, e2⟩ := T.exists_face hab hc
    exact ⟨z, Or.inr ⟨hz.cyclic_right, hba, e1, e2⟩⟩

/-- Where all edges are inner, some cusp lies between any two. -/
theorem exists_sbtw_of_isInnerEdge (hin : ∀ i, T.IsInnerEdge i) {a b : C} (hab : a ≠ b) :
    ∃ c, sbtw a c b := by
  by_cases he : T.IsEdge s(a, b)
  · obtain ⟨i, hi⟩ := T.isEdge_iff_exists.1 he
    exact hin i a b hi
  · obtain ⟨u, v, -, hu, -⟩ := T.exists_isEdge_crosses hab he
    exact ⟨u, hu⟩

/-- There are finitely many punctures. -/
theorem finite_quotient_orbitRel [Finite ι] (T : IdealTriangulation G p cusp ι) :
    Finite (Quotient (MulAction.orbitRel G C)) := by
  have hl : ∀ i, ∃ q : C × C, T.label s(q.1, q.2) = some i := fun i => by
    obtain ⟨s, hs⟩ := T.exists_label_eq i
    induction s using Sym2.ind with
    | _ a b => exact ⟨(a, b), hs⟩
  choose q hq using hl
  refine Finite.of_surjective (fun x : ι ⊕ ι =>
    (Quotient.mk (MulAction.orbitRel G C) (x.elim (fun i => (q i).1) fun i => (q i).2))) ?_
  refine Quotient.ind fun v => ?_
  -- a cusp is an end of a lifted edge
  obtain ⟨x, i, hx⟩ : ∃ x i, T.label s(v, x) = some i := by
    obtain ⟨a, x, y, ⟨-, e1, e2, e3⟩, rfl | rfl | rfl⟩ := exists_isCorner_of_cusp T.not_crosses
      T.finite_crosses T.exists_crosses T.exists_three v
    exacts [⟨_, T.isEdge_iff_exists.mp e1⟩, ⟨_, T.isEdge_iff_exists.mp e2⟩,
      ⟨_, T.isEdge_iff_exists.mp e3⟩]
  obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i (hq i) hx
  rw [Sym2.map_mk, Sym2.eq_iff] at hg
  rcases hg with ⟨h, -⟩ | ⟨-, h⟩
  · exact ⟨Sum.inl i, (Quotient.sound (MulAction.mem_orbit_iff.2 ⟨g, h⟩)).symm⟩
  · exact ⟨Sum.inr i, (Quotient.sound (MulAction.mem_orbit_iff.2 ⟨g, h⟩)).symm⟩

omit [CircularOrder C] in
/-- Every cusp lies over one puncture. -/
theorem existsUnique_mem_orbit_out (d : C) :
    ∃! j : Quotient (MulAction.orbitRel G C), d ∈ MulAction.orbit G j.out := by
  refine ⟨Quotient.mk _ d, ?_, fun j hj => ?_⟩
  · exact MulAction.orbitRel_apply.1
      ((MulAction.orbitRel G C).symm (@Quotient.mk_out _ (MulAction.orbitRel G C) d))
  · rw [← j.out_eq]
    exact (Quotient.sound (MulAction.orbitRel_apply.2 hj)).symm

variable [Fintype ι] {K : Type*} [Field K]

section Kernel

variable [CharZero K]

/-- **The kernel of the adjacency matrix.**  A weight that it annihilates is the sum of the values
at the two ends of an invariant function on the cusps, also where there are boundary arcs. -/
theorem exists_add_of_sum_adjacency_mul {w : ι → K}
    (hw : ∀ i, ∑ k, (T.adjacency i k : K) * w k = 0) :
    ∃ r : C → K, (∀ (g : G) (c : C), r (g • c) = r c) ∧
      ∀ (a b : C) (i : ι), T.label s(a, b) = some i → w i = r a + r b := by
  have := T.isFareyAction
  let W : C → C → K := fun a b => (T.label s(a, b)).elim 0 w
  have W_comm : ∀ a b, W a b = W b a := fun a b => by simp only [W, Sym2.eq_swap]
  have W_eq : ∀ {a b : C} {i : ι}, T.label s(a, b) = some i → W a b = w i := fun h => by
    simp only [W, h, Option.elim_some]
  -- the weight of a corner, the same for two corners along a common side
  let X : C → C × C → K := fun v q => (W v q.1 + W v q.2 - W q.1 q.2) / 2
  have step : ∀ {v x y z : C}, IsCorner T.label v x y → IsCorner T.label v y z →
      X v (x, y) = X v (y, z) := by
    rintro v x y z ⟨h1, evx, exy, eyv⟩ ⟨h1', evy, eyz, ezv⟩
    have hq : T.IsLiftedSquare z v x y := by
      obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
      have := hbot x
      have := hbot y
      have := hbot z
      refine ⟨?_, ?_, ezv, evx, exy, eyz, evy⟩ <;> simp only [hL] at * <;> grind
    obtain ⟨i, hi⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.2
    obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
    obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
    obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
    obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
    have e := hw i
    rw [hq.sum_adjacency_mul hi ha hb hc hd] at e
    simp only [X, W_eq hi, W_eq hb, W_eq hc, W_comm v z, W_eq ha, W_eq hd]
    linear_combination (-(1 : K) / 2) * e
  have const : ∀ {v : C} {q q' : C × C}, IsCorner T.label v q.1 q.2 →
      IsCorner T.label v q'.1 q'.2 → X v q = X v q' := by
    intro v q q' h h'
    have hchain := reflTransGen_isCorner T.not_crosses T.finite_crosses T.exists_crosses h h'
    simp only [Prod.mk.eta] at hchain
    clear h'
    induction hchain with
    | refl => rfl
    | @tail q₁ q₂ _ hadj ih =>
      obtain ⟨x₁, y₁⟩ := q₁
      obtain ⟨x₂, y₂⟩ := q₂
      obtain ⟨c1, c2, rfl | rfl⟩ := hadj
      · exact ih.trans (step c1 c2)
      · exact ih.trans (step c2 c1).symm
  have hex : ∀ v : C, ∃ q : C × C, IsCorner T.label v q.1 q.2 := by
    intro v
    obtain ⟨a, x, y, h, rfl | rfl | rfl⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three v
    exacts [⟨(x, y), h⟩, ⟨(y, a), h.rotate⟩, ⟨(a, x), h.rotate.rotate⟩]
  choose q hq using hex
  have main : ∀ {a b z : C} {i : ι}, T.label s(a, b) = some i → IsCorner T.label a b z →
      w i = X a (q a) + X b (q b) := fun {a b z i} h hc => by
    rw [const (hq a) (q' := (b, z)) hc, const (hq b) (q' := (z, a)) hc.rotate]
    simp only [X, W_eq h, W_comm b a, W_comm b z, W_comm a z]
    ring
  refine ⟨fun v => X v (q v), fun g v => ?_, fun a b i h => ?_⟩
  · have hc : IsCorner T.label (g • v) (g • (q v).1) (g • (q v).2) :=
      (isCorner_smul_iff (fun g x y => T.label_smul_mk g x y) g).2 (hq v)
    beta_reduce
    rw [const (hq (g • v)) (q' := (g • (q v).1, g • (q v).2)) hc]
    simp only [X, W, T.label_smul_mk]
  · obtain ⟨z, hz | hz⟩ := exists_isCorner_of_label h
    · exact main h hz
    · exact (main (by rwa [Sym2.eq_swap]) hz).trans (add_comm _ _)

end Kernel

section Boundary

variable {a b z : C} {i j k : ι}

omit [Fintype ι] in
/-- The corners that start with a lift of a boundary arc are the translates of one. -/
theorem image_cornerSet_left_of_boundary (hab : ∀ c, ¬ sbtw a c b) (hz : sbtw a b z)
    (hi : T.label s(a, b) = some i) (hj : T.label s(a, z) = some j)
    (hk : T.label s(b, z) = some k) (l : ι) :
    tripleOrbit G '' T.cornerSet i l = {q | l = j ∧ q = tripleOrbit G (a, b, z)} := by
  have := T.isFareyAction
  ext q
  constructor
  · rintro ⟨⟨v, x, y⟩, ⟨hs, hvx, hvy, hxy⟩, rfl⟩
    obtain ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := T.exists_smul_eq_mk hi hvx <;>
      obtain ⟨y, rfl⟩ := MulAction.surjective g y
    · have hyz : y = z := T.corner_unique ((sbtw_smul_iff g).1 hs) hz ((T.isEdge_smul_iff g).1 hxy)
        (T.isEdge_comm.1 ((T.isEdge_smul_iff g).1 (T.isEdge_of_label_eq_some hvy)))
        (T.isEdge_of_label_eq_some hk) (T.isEdge_comm.1 (T.isEdge_of_label_eq_some hj))
      subst hyz
      rw [T.label_smul_mk] at hvy
      exact ⟨Option.some.inj (hvy.symm.trans hj), (tripleOrbit_eq_iff.2 ⟨g, rfl, rfl, rfl⟩).symm⟩
    · exact absurd ((sbtw_smul_iff g).1 hs).cyclic_left (hab y)
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, ⟨hz, hi, hj, T.isEdge_of_label_eq_some hk⟩, rfl⟩

omit [Fintype ι] in
/-- The corners that end with a lift of a boundary arc are the translates of one. -/
theorem image_cornerSet_right_of_boundary (hab : ∀ c, ¬ sbtw a c b) (hz : sbtw a b z)
    (hi : T.label s(a, b) = some i) (hj : T.label s(a, z) = some j)
    (hk : T.label s(b, z) = some k) (l : ι) :
    tripleOrbit G '' T.cornerSet l i = {q | l = k ∧ q = tripleOrbit G (b, z, a)} := by
  have := T.isFareyAction
  have hj' : T.IsEdge s(z, a) := T.isEdge_comm.1 (T.isEdge_of_label_eq_some hj)
  ext q
  constructor
  · rintro ⟨⟨v, x, y⟩, ⟨hs, hvx, hvy, hxy⟩, rfl⟩
    obtain ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := T.exists_smul_eq_mk hi hvy <;>
      obtain ⟨x, rfl⟩ := MulAction.surjective g x
    · exact absurd ((sbtw_smul_iff g).1 hs) (hab x)
    · have hxz : x = z := T.face_unique ((sbtw_smul_iff g).1 hs) hz.cyclic_left
        ((T.isEdge_smul_iff g).1 (T.isEdge_of_label_eq_some hvx)) ((T.isEdge_smul_iff g).1 hxy)
        (T.isEdge_of_label_eq_some hk) hj'
      subst hxz
      rw [T.label_smul_mk] at hvx
      exact ⟨Option.some.inj (hvx.symm.trans hk), (tripleOrbit_eq_iff.2 ⟨g, rfl, rfl, rfl⟩).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, ⟨hz.cyclic_left, hk, by rwa [Sym2.eq_swap], hj'⟩, rfl⟩

/-- **The row of a boundary arc** `ab` of the adjacency matrix, read on the face `abz`. -/
theorem sum_adjacency_mul_of_boundary (hab : ∀ c, ¬ sbtw a c b) (hz : sbtw a b z)
    (hi : T.label s(a, b) = some i) (hj : T.label s(a, z) = some j)
    (hk : T.label s(b, z) = some k) (w : ι → K) :
    ∑ l, (T.adjacency i l : K) * w l = w j - w k := by
  classical
  have := T.isFareyAction
  have hcard : ∀ (P : Prop) [Decidable P] (q₀ : Quotient (MulAction.orbitRel G (C × C × C))),
      {q | P ∧ q = q₀}.ncard = if P then 1 else 0 := fun P _ q₀ => by
    by_cases hP : P <;> simp [hP]
  simp only [adjacency, cornerCount_eq, image_cornerSet_left_of_boundary hab hz hi hj hk,
    image_cornerSet_right_of_boundary hab hz hi hj hk, hcard]
  simp [sub_mul, Finset.sum_sub_distrib]

open Classical in
omit [Fintype ι] in
/-- A combination of the numbers of ends at the punctures, read at the ends of an edge: it is the
sum of the coefficients of the two punctures there. -/
theorem sum_mul_cuspEndCount_eq_add (s : Finset C) (r : C → K) (h : T.label s(a, b) = some i) :
    ∑ c ∈ s, r c * (T.cuspEndCount c i : K) =
      ∑ c ∈ s with a ∈ MulAction.orbit G c, r c + ∑ c ∈ s with b ∈ MulAction.orbit G c, r c := by
  simp only [T.cuspEndCount_eq _ h, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast
  simp only [mul_add, mul_ite, mul_one, mul_zero]

open Classical in
/-- **The combinations of the numbers of ends in the kernel** of the adjacency matrix are those in
which the two ends of every boundary arc have the same coefficient. -/
theorem sum_cuspEndCount_mul_adjacency_eq_zero_iff (s : Finset C) (r : C → K) :
    (∀ f, ∑ e, (∑ c ∈ s, r c * (T.cuspEndCount c e : K)) * (T.adjacency e f : K) = 0) ↔
      ∀ a b : C, a ≠ b → (∀ c, ¬ sbtw a c b) →
        ∑ c ∈ s with a ∈ MulAction.orbit G c, r c = ∑ c ∈ s with b ∈ MulAction.orbit G c, r c := by
  have := T.isFareyAction
  have hrow : ∀ f, ∑ e, (∑ c ∈ s, r c * (T.cuspEndCount c e : K)) * (T.adjacency e f : K) =
      -∑ e, (T.adjacency f e : K) * ∑ c ∈ s, r c * (T.cuspEndCount c e : K) := fun f => by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [adjacency]
    push_cast
    ring
  -- the row of a boundary arc
  have hbd : ∀ {a b : C} {f : ι}, T.label s(a, b) = some f → (∀ c, ¬ sbtw a c b) →
      ∑ e, (T.adjacency f e : K) * ∑ c ∈ s, r c * (T.cuspEndCount c e : K) =
        ∑ c ∈ s with a ∈ MulAction.orbit G c, r c - ∑ c ∈ s with b ∈ MulAction.orbit G c, r c := by
    intro a b f hf hab
    obtain ⟨z, ⟨hz, -, e1, e2⟩ | ⟨hz, -, e1, e2⟩⟩ := exists_isCorner_of_label hf
    · obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 e2
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 e1
      rw [Sym2.eq_swap] at hj
      rw [sum_adjacency_mul_of_boundary hab hz hf hj hk, sum_mul_cuspEndCount_eq_add s r hj,
        sum_mul_cuspEndCount_eq_add s r hk]
      ring
    · exact absurd hz.cyclic_left (hab z)
  simp only [hrow, neg_eq_zero]
  constructor
  · intro h a b hne hab
    obtain ⟨f, hf⟩ : ∃ f, T.label s(a, b) = some f := by
      by_contra! hf
      obtain ⟨u, v, -, hu, -⟩ := T.exists_isEdge_crosses hne fun he => by
        obtain ⟨f, h⟩ := T.isEdge_iff_exists.1 he
        exact hf f h
      exact hab u hu
    exact sub_eq_zero.1 ((hbd hf hab).symm.trans (h f))
  · intro h f
    by_cases hin : T.IsInnerEdge f
    · obtain ⟨t, ht⟩ := T.exists_label_eq f
      induction t using Sym2.ind with
      | _ v₂ v₄ =>
        obtain ⟨v₁, v₃, hq⟩ := exists_isLiftedSquare_of_isInnerEdge hin ht
        obtain ⟨a, ha⟩ := T.isEdge_iff_exists.mp hq.2.2.1
        obtain ⟨b, hb⟩ := T.isEdge_iff_exists.mp hq.2.2.2.1
        obtain ⟨c, hc⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.1
        obtain ⟨d, hd⟩ := T.isEdge_iff_exists.mp hq.2.2.2.2.2.1
        rw [hq.sum_adjacency_mul ht ha hb hc hd]
        simp only [sum_mul_cuspEndCount_eq_add s r ha, sum_mul_cuspEndCount_eq_add s r hb,
          sum_mul_cuspEndCount_eq_add s r hc, sum_mul_cuspEndCount_eq_add s r hd]
        ring
    · simp only [IsInnerEdge, not_forall, not_exists] at hin
      obtain ⟨a, b, hf, hab⟩ := hin
      rw [hbd hf hab, h a b (T.isEdge_of_label_eq_some hf).ne hab, sub_self]

/-- Where all edges are inner, the vector of numbers of ends at every puncture is in the kernel. -/
theorem sum_cuspEndCount_mul_adjacency (hin : ∀ i, T.IsInnerEdge i) (c : C) (f : ι) :
    ∑ e, (T.cuspEndCount c e : K) * (T.adjacency e f : K) = 0 := by
  simpa using (sum_cuspEndCount_mul_adjacency_eq_zero_iff (T := T) {c} (1 : C → K)).2
    (fun _ _ hne hab => absurd (exists_sbtw_of_isInnerEdge hin hne) (not_exists.2 hab)) f

end Boundary

end IdealTriangulation

end FareySet
