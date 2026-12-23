/-
The second cohomology of the triangulated Fermat surface from values on the triangles.
-/
import Canon.Lemmas.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.CassonGordon.CyclicSurface.Classes

/-!
# The second cohomology of the Fermat surface

A class of degree two has primitives on the colours, primitives of their differences, and then
numbers on the triangles.  The alternating sum of these numbers determines the class: it is the
integral over the surface.  The numbers of a cup product are products of numbers on the edges.

## Main definitions

* `Knot.CassonGordon.CyclicSurface.signedSum`: the alternating sum.
* `Knot.CassonGordon.CyclicSurface.totalDegree`: the integral, an injective functional.

## Main results

* `Knot.CassonGordon.CyclicSurface.exists_primitive_of_signedSum_eq_zero`: over the surface.
* `Knot.CassonGordon.CyclicSurface.totalDegree_cup`: the integral of a cup product.
-/

open Set Function AlgebraicTopology

noncomputable section

namespace AlgebraicTopology

universe u v w

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A B C : Type v}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C]

/-- The value of a product of cochains of degree zero at a point. -/
theorem cochainCupAux_zero_vertexAt (m : A →ₗ[R] B →ₗ[R] C) (φ : singularCochain X A 0)
    (ψ : singularCochain X B 0) (x : X) :
    cochainCupAux m 0 0 0 φ ψ (SingularSimplex.vertexAt x) =
      m (φ (SingularSimplex.vertexAt x)) (ψ (SingularSimplex.vertexAt x)) := by
  have h : ∀ f : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 0,
      (TopCat.toSSet.obj (TopCat.of X)).map f.op (SingularSimplex.vertexAt x) =
        SingularSimplex.vertexAt x := fun f => SingularSimplex.ext_toMap fun t => by
    rw [SingularSimplex.toMap_map_op_apply]
    exact congrArg _ (Subsingleton.elim _ _)
  rw [cochainCupAux_apply, h, h]

end AlgebraicTopology

namespace Knot.CassonGordon.CyclicSurface

variable {N : ℕ}

/-- The sign of a triangle. -/
def triangleSign (t : Triangle N) : ℚ := bif t.2 then -1 else 1

/-- The sum of numbers on the triangles with the signs of their levels. -/
def signedSum [NeZero N] : (Triangle N → ℚ) →ₗ[ℚ] ℚ where
  toFun τ := ∑ t, triangleSign t * τ t
  map_add' τ τ' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c τ := by simp [Finset.mul_sum, mul_left_comm]

/-- The numbers on the triangles coming from numbers on the edges. -/
def fromEdges : EdgeData N →ₗ[ℚ] (Triangle N → ℚ) where
  toFun e t := e 0 (t.vertex 0) (t.vertex 1) + e 1 (t.vertex 1) (t.vertex 2) -
    e 2 (t.vertex 0) (t.vertex 2)
  map_add' e e' := funext fun t => by simp; ring
  map_smul' c e := funext fun t => by simp; ring

variable [NeZero N]

/-- A sum over the triangles is a sum over the vertices of the first two colours and the level. -/
theorem sum_triangle (F : Triangle N → ℚ) :
    ∑ t, F t = ∑ a, ∑ b, (F ((a, b), false) + F ((a, b), true)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => add_comm _ _

/-- Numbers coming from the edges have alternating sum zero. -/
theorem signedSum_fromEdges (e : EdgeData N) : signedSum (fromEdges e) = 0 := by
  show ∑ t, triangleSign t * fromEdges e t = 0
  rw [sum_triangle]
  simp only [triangleSign, fromEdges, LinearMap.coe_mk, AddHom.coe_mk, Triangle.vertex,
    Triangle.level, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Bool.cond_true, Bool.cond_false, zero_sub]
  have h1 : ∑ a, ∑ b, e 1 b (1 - a - b) = ∑ a, ∑ b, e 1 b (-a - b) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun a => ∑ b, e 1 b (1 - a - b)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp
  have h2 : ∀ a, ∑ b, e 2 a (1 - a - b) = ∑ b, e 2 a (-a - b) := fun a => by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun b => e 2 a (1 - a - b)]
    exact Finset.sum_congr rfl fun b _ => by simp; ring_nf
  simp only [one_mul, neg_mul, neg_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
  ring

/-- **Numbers with alternating sum zero come from the edges.** -/
theorem exists_fromEdges_eq {τ : Triangle N → ℚ} (hτ : signedSum τ = 0) :
    ∃ e, fromEdges e = τ := by
  classical
  by_contra hne
  obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := LinearMap.range (fromEdges (N := N))) hne inferInstance
  have hk : ∀ e, f (fromEdges e) = 0 := fun e => by
    have : f (fromEdges e) ∈ (LinearMap.range fromEdges).map f := ⟨_, ⟨e, rfl⟩, rfl⟩
    rwa [hker, Submodule.mem_bot] at this
  set z : Triangle N → ℚ := fun t => f (Pi.single t 1) with hz
  have hexp : ∀ σ : Triangle N → ℚ, f σ = ∑ t, σ t * z t := fun σ => by
    conv_lhs => rw [pi_eq_sum_univ' σ]
    simp [map_sum, hz]
  -- the functional changes sign across every edge
  have hedge : ∀ k a b, ∑ t, fromEdges (Pi.single k (Pi.single a (Pi.single b 1))) t * z t = 0 :=
    fun k a b => by rw [← hexp, hk]
  have h0 : ∀ a b, z ((a, b), false) + z ((a, b), true) = 0 := fun a b => by
    have := hedge 0 a b
    rw [sum_triangle] at this
    simpa [fromEdges, Triangle.vertex, Pi.single_apply, ite_apply, Finset.sum_add_distrib] using
      this
  have h1 : ∀ a b, z ((a, b), false) + z ((a + 1, b), true) = 0 := fun a b => by
    have := hedge 1 b (-a - b)
    rw [sum_triangle] at this
    have e1 : ∀ x, (-x - b : ZMod N) = -a - b ↔ x = a := fun x => by
      constructor <;> intro h
      · linear_combination -h
      · rw [h]
    have e2 : ∀ x, (1 - x - b : ZMod N) = -a - b ↔ x = a + 1 := fun x => by
      constructor <;> intro h
      · linear_combination -h
      · rw [h]; ring
    simpa [fromEdges, Triangle.vertex, Triangle.level, Pi.single_apply, ite_apply,
      Finset.sum_add_distrib, e1, e2] using this
  have h2 : ∀ a b, z ((a, b), false) + z ((a, b + 1), true) = 0 := fun a b => by
    have := hedge 2 a (-a - b)
    rw [sum_triangle] at this
    have e1 : ∀ x, (-a - x : ZMod N) = -a - b ↔ x = b := fun x => by
      constructor <;> intro h
      · linear_combination -h
      · rw [h]
    have e2 : ∀ x, (1 - a - x : ZMod N) = -a - b ↔ x = b + 1 := fun x => by
      constructor <;> intro h
      · linear_combination -h
      · rw [h]; ring
    simp [fromEdges, Triangle.vertex, Triangle.level, Pi.single_apply, ite_apply,
      Finset.sum_add_distrib, e1, e2] at this
    linarith
  have hb : ∀ a b, z ((a, b + 1), false) = z ((a, b), false) := fun a b => by
    linarith [h0 a (b + 1), h2 a b]
  have ha : ∀ a b, z ((a + 1, b), false) = z ((a, b), false) := fun a b => by
    linarith [h0 (a + 1) b, h1 a b]
  have hb' : ∀ a b, z ((a, b), false) = z ((a, 0), false) := fun a b => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod N) = b := ⟨b.val, ZMod.natCast_zmod_val b⟩
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, hb, ih]
  have ha' : ∀ a, z ((a, 0), false) = z ((0, 0), false) := fun a => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ZMod N) = a := ⟨a.val, ZMod.natCast_zmod_val a⟩
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ha, ih]
  refine hf ?_
  have hsign : ∀ t : Triangle N, z t = triangleSign t * z ((0, 0), false) := by
    rintro ⟨⟨a, b⟩, _ | _⟩
    · simp [triangleSign, hb' a b, ha' a]
    · have := h0 a b
      rw [hb' a b, ha' a] at this
      simp only [triangleSign, Bool.cond_true]
      linarith
  rw [hexp]
  calc ∑ t, τ t * z t = signedSum τ * z ((0, 0), false) := by
        show _ = (∑ t, triangleSign t * τ t) * _
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by rw [hsign t]; ring
    _ = 0 := by rw [hτ, zero_mul]

/-- The locally constant cochain with the given numbers on the stars of the triangles. -/
def triangleCochain (τ : Triangle N → ℚ) : singularCochain (CyclicSurface N) ℚ 0 :=
  pieceCochain triangleStar τ

omit [NeZero N] in
/-- A point of the star of a triangle is in the stars of its edges. -/
theorem mem_edgeStar_of_mem_triangleStar {t : Triangle N} {p : CyclicSurface N}
    (hp : p ∈ triangleStar t) (k : Fin 3) :
    p ∈ edgeStar k (t.vertex (fstColour k), t.vertex (sndColour k)) :=
  ⟨mem_iInter₂.1 hp _ (Finset.mem_univ _), mem_iInter₂.1 hp _ (Finset.mem_univ _)⟩

/-- The value of combined edge cochains on the star of a triangle. -/
theorem edgeCochain_combination_apply (e : EdgeData N) {t : Triangle N} {p : CyclicSurface N}
    (hp : p ∈ triangleStar t) :
    edgeCochain 0 e (SingularSimplex.vertexAt p) + edgeCochain 1 e (SingularSimplex.vertexAt p) -
      edgeCochain 2 e (SingularSimplex.vertexAt p) = fromEdges e t := by
  rw [edgeCochain_apply 0 e (mem_edgeStar_of_mem_triangleStar hp 0),
    edgeCochain_apply 1 e (mem_edgeStar_of_mem_triangleStar hp 1),
    edgeCochain_apply 2 e (mem_edgeStar_of_mem_triangleStar hp 2)]
  rfl

variable [Fact (1 < N)]

/-- **Exactness over the surface**: primitives on the colours and of their differences, with
numbers of alternating sum zero on the triangles. -/
theorem exists_primitive_of_signedSum_eq_zero {X : Type} [TopologicalSpace X]
    (p : C(X, CyclicSurface N)) {φ : singularCochain X ℚ 2}
    (hφ : singularCoboundary ℚ X ℚ 2 φ = 0) {f : Fin 3 → singularCochain X ℚ 1}
    {h : Fin 3 → singularCochain X ℚ 0} {τ : Triangle N → ℚ}
    (hf : ∀ k, IsVanishingOn (φ - singularCoboundary ℚ X ℚ 1 (f k)) (p ⁻¹' colourSet k))
    (hh : ∀ k, IsVanishingOn (f (fstColour k) - f (sndColour k) -
      singularCoboundary ℚ X ℚ 0 (h k)) (p ⁻¹' edgeSet k))
    (hτ : IsVanishingOn (h 0 + h 1 - h 2 - singularCochainMap ℚ ℚ 0 p (triangleCochain τ))
      (p ⁻¹' tripleSet)) (h0 : signedSum τ = 0) :
    ∃ c, singularCoboundary ℚ X ℚ 1 c = φ := by
  obtain ⟨e, rfl⟩ := exists_fromEdges_eq h0
  let h' : Fin 3 → singularCochain X ℚ 0 := fun k =>
    h k - singularCochainMap ℚ ℚ 0 p (edgeCochain k e)
  have hh' : ∀ k, IsVanishingOn (f (fstColour k) - f (sndColour k) -
      singularCoboundary ℚ X ℚ 0 (h' k)) (p ⁻¹' edgeSet k) := fun k => by
    have hv := (isVanishingOn_coboundary_edgeCochain k e).singularCochainMap ℚ p
    rw [singularCochainMap_singularCoboundary] at hv
    have := (hh k).add hv
    simp only [h', map_sub]
    convert this using 1
    abel
  refine exists_primitive_cover (u₀₁ := h' 0) (u₀₂ := h' 2) (u₁₂ := h' 1)
    ((isOpen_colourSet 0).preimage p.continuous) ((isOpen_colourSet 1).preimage p.continuous)
    ((isOpen_colourSet 2).preimage p.continuous)
    (by rw [← preimage_union, ← preimage_union, colourSet_union, preimage_univ]) hφ (hf 0) (hf 1)
    (hf 2) (hh' 0) (hh' 2) (hh' 1) ?_
  rw [← preimage_inter, ← preimage_inter]
  rw [isVanishingOn_zero_iff] at hτ ⊢
  intro x hx
  have h1 := hτ x hx
  obtain ⟨t, ht⟩ := mem_iUnion.1 (tripleSet_eq (N := N) ▸ hx : p x ∈ ⋃ t, triangleStar t)
  have hat : ∀ g : singularCochain (CyclicSurface N) ℚ 0,
      singularCochainMap ℚ ℚ 0 p g (SingularSimplex.vertexAt x) =
        g (SingularSimplex.vertexAt (p x)) := fun g => by
    rw [singularCochainMap_apply]
    exact congrArg g (SingularSimplex.ext_toMap fun z => by
      rw [toMap_singularSimplexMap, SingularSimplex.vertexAt, SingularSimplex.vertexAt,
        SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
      rfl)
  simp only [Pi.add_apply, Pi.sub_apply, hat] at h1
  rw [triangleCochain, pieceCochain_apply pairwise_disjoint_triangleStar _ ht] at h1
  simp only [h', Pi.add_apply, Pi.sub_apply, hat]
  linarith [edgeCochain_combination_apply e ht]

/-- The class `x` of degree two has numbers `τ` on the triangles. -/
def HasTriangleData (x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2) (τ : Triangle N → ℚ) :
    Prop :=
  ∃ (φ : singularCocyclesB ℚ (CyclicSurface N) ℚ 2)
    (f : Fin 3 → singularCochain (CyclicSurface N) ℚ 1)
    (h : Fin 3 → singularCochain (CyclicSurface N) ℚ 0),
    Submodule.Quotient.mk φ = x ∧
      (∀ k, IsVanishingOn (φ.1 - singularCoboundary ℚ (CyclicSurface N) ℚ 1 (f k))
        (colourSet k)) ∧
      (∀ k, IsVanishingOn (f (fstColour k) - f (sndColour k) -
        singularCoboundary ℚ (CyclicSurface N) ℚ 0 (h k)) (edgeSet k)) ∧
      IsVanishingOn (h 0 + h 1 - h 2 - triangleCochain τ) tripleSet

omit [Fact (1 < N)] in
/-- The numbers of a sum. -/
theorem HasTriangleData.add {x y : singularCohomologyB ℚ (CyclicSurface N) ℚ 2}
    {τ τ' : Triangle N → ℚ} (h : HasTriangleData x τ) (h' : HasTriangleData y τ') :
    HasTriangleData (x + y) (τ + τ') := by
  obtain ⟨φ, f, g, rfl, h1, h2, h3⟩ := h
  obtain ⟨φ', f', g', rfl, h1', h2', h3'⟩ := h'
  refine ⟨φ + φ', f + f', g + g', rfl, fun k => ?_, fun k => ?_, ?_⟩
  · have := (h1 k).add (h1' k)
    rw [Submodule.coe_add, Pi.add_apply, map_add]
    convert this using 1
    abel
  · have := (h2 k).add (h2' k)
    simp only [Pi.add_apply, map_add]
    convert this using 1
    abel
  · have := h3.add h3'
    have he : triangleCochain (τ + τ') = triangleCochain τ + triangleCochain τ' := by
      funext z
      simp only [triangleCochain, pieceCochain, Pi.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [he, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    convert this using 1
    abel

omit [Fact (1 < N)] in
/-- The numbers of a multiple. -/
theorem HasTriangleData.smul {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2}
    {τ : Triangle N → ℚ} (c : ℚ) (h : HasTriangleData x τ) : HasTriangleData (c • x) (c • τ) := by
  obtain ⟨φ, f, g, rfl, h1, h2, h3⟩ := h
  refine ⟨c • φ, c • f, c • g, rfl, fun k => ?_, fun k => ?_, ?_⟩
  · rw [Submodule.coe_smul, Pi.smul_apply, map_smul, ← smul_sub]
    exact (h1 k).smul c
  · simp only [Pi.smul_apply, map_smul, ← smul_sub]
    exact (h2 k).smul c
  · have he : triangleCochain (c • τ) = c • triangleCochain τ := by
      funext z
      simp only [triangleCochain, pieceCochain, Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
    rw [he, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← smul_add, ← smul_sub, ← smul_sub]
    exact h3.smul c

/-- **Every class of degree two has numbers on the triangles.** -/
theorem exists_triangleData (x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2) :
    ∃ τ, HasTriangleData x τ := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  have hd : ∀ S : Set (CyclicSurface N),
      IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ 2 φ.1) S := fun S =>
    (mem_singularCocycles_iff.1 φ.2).symm ▸ isVanishingOn_zero _ _
  have hf : ∀ k, ∃ f, IsVanishingOn (φ.1 - singularCoboundary ℚ (CyclicSurface N) ℚ 1 f)
      (colourSet k) := fun k =>
    exists_primitive_iUnion (isOpen_star k) (fun _ _ h => disjoint_star k h) (hd _) fun x => by
      obtain ⟨t, ht⟩ := exists_star_eq_face k x
      rw [ht]
      exact exists_primitive_face _ (Finset.singleton_nonempty k) t (hd _)
  choose f hf using hf
  have hh : ∀ k, ∃ h, IsVanishingOn (f (fstColour k) - f (sndColour k) -
      singularCoboundary ℚ (CyclicSurface N) ℚ 0 h) (edgeSet k) := fun k => by
    have hc : IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ 1
        (f (fstColour k) - f (sndColour k))) (⋃ q, edgeStar k q) := by
      rw [← edgeSet_eq, edgeSet, map_sub]
      simpa using ((hf (sndColour k)).mono inter_subset_right).sub
        ((hf (fstColour k)).mono inter_subset_left)
    rw [edgeSet_eq]
    refine exists_primitive_iUnion (isOpen_edgeStar k) (pairwise_disjoint_edgeStar k) hc
      fun q => ?_
    obtain ⟨t, ht₁, ht₂⟩ := exists_vertex_eq k q
    rw [edgeStar_eq_face ht₁ ht₂]
    refine exists_primitive_face _ (Finset.insert_nonempty _ _) t ?_
    rw [← edgeStar_eq_face ht₁ ht₂]
    exact hc.mono (subset_iUnion _ q)
  choose g hg using hh
  refine ⟨fun t => (g 0 + g 1 - g 2) (SingularSimplex.vertexAt
    (faceCentre Finset.univ Finset.univ_nonempty t)), φ, f, g, rfl, hf, hg, ?_⟩
  rw [isVanishingOn_zero_iff, tripleSet_eq]
  intro p hp
  obtain ⟨t, ht⟩ := mem_iUnion.1 hp
  rw [Pi.sub_apply, triangleCochain, pieceCochain_apply pairwise_disjoint_triangleStar _ ht,
    sub_eq_zero]
  refine eq_centre_of_mem_face Finset.univ _ t ?_ ht
  intro σ hσ
  have hv : ∀ k, IsVanishingOn (f (fstColour k) - f (sndColour k) -
      singularCoboundary ℚ (CyclicSurface N) ℚ 0 (g k)) (triangleStar t) := fun k =>
    (hg k).mono fun z hz => edgeSet_eq (N := N) k ▸
      mem_iUnion.2 ⟨_, mem_edgeStar_of_mem_triangleStar hz k⟩
  have := (((hv 2).sub (hv 0)).sub (hv 1)) σ hσ
  simp [fstColour, sndColour, map_sub, map_add] at this ⊢
  linarith

/-- Numbers of alternating sum zero belong to the zero class. -/
theorem HasTriangleData.eq_zero {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2}
    {τ : Triangle N → ℚ} (h : HasTriangleData x τ) (h0 : signedSum τ = 0) : x = 0 := by
  obtain ⟨φ, f, g, rfl, h1, h2, h3⟩ := h
  obtain ⟨c, hc⟩ := exists_primitive_of_signedSum_eq_zero (ContinuousMap.id _)
    (mem_singularCocycles_iff.1 φ.2) h1 h2
    (by rw [singularCochainMap_id]; exact h3) h0
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨c, hc⟩)

/-- **The numbers of the zero class have alternating sum zero.** -/
theorem HasTriangleData.signedSum_eq_zero {τ : Triangle N → ℚ}
    (h : HasTriangleData (0 : singularCohomologyB ℚ (CyclicSurface N) ℚ 2) τ) :
    signedSum τ = 0 := by
  obtain ⟨φ, f, g, hx, h1, h2, h3⟩ := h
  obtain ⟨c, hc⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hx)
  have hu : ∀ k, ∃ u, IsVanishingOn (f k - c - singularCoboundary ℚ (CyclicSurface N) ℚ 0 u)
      (colourSet k) := fun k => by
    have hcl : IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ 1 (f k - c))
        (⋃ x, star k x) := by
      have := (isVanishingOn_zero (A := ℚ) 2 (colourSet k)).sub (h1 k)
      rw [map_sub, hc]
      simpa [colourSet] using this
    refine exists_primitive_iUnion (isOpen_star k) (fun _ _ h => disjoint_star k h) hcl
      fun x => ?_
    obtain ⟨t, ht⟩ := exists_star_eq_face k x
    rw [ht]
    refine exists_primitive_face _ (Finset.singleton_nonempty k) t ?_
    rw [← ht]
    exact hcl.mono (subset_iUnion _ x)
  choose u hu using hu
  let r : Fin 3 → singularCochain (CyclicSurface N) ℚ 0 := fun k =>
    g k - u (fstColour k) + u (sndColour k)
  have hr : ∀ k, IsVanishingOn (singularCoboundary ℚ (CyclicSurface N) ℚ 0 (r k)) (edgeSet k) :=
    fun k => by
      have := (((hu (fstColour k)).mono inter_subset_left).sub
        ((hu (sndColour k)).mono inter_subset_right)).sub (h2 k)
      rw [edgeSet]
      simp only [r, map_add, map_sub]
      convert this using 1
      abel
  choose t ht₁ ht₂ using exists_vertex_eq (N := N)
  let e : EdgeData N := fun k a b => r k (SingularSimplex.vertexAt
    (faceCentre {fstColour k, sndColour k} (Finset.insert_nonempty _ _) (t k (a, b))))
  suffices τ = fromEdges e by rw [this, signedSum_fromEdges]
  funext s
  have hp := faceCentre_mem Finset.univ Finset.univ_nonempty s
  set p := faceCentre Finset.univ Finset.univ_nonempty s
  have hval : ∀ k, r k (SingularSimplex.vertexAt p) =
      e k (s.vertex (fstColour k)) (s.vertex (sndColour k)) := fun k => by
    have hmem := mem_edgeStar_of_mem_triangleStar hp k
    rw [edgeStar_eq_face (ht₁ k (_, _)) (ht₂ k (_, _))] at hmem
    refine eq_centre_of_mem_face _ _ _ ?_ hmem
    rw [← edgeStar_eq_face (ht₁ k (_, _)) (ht₂ k (_, _))]
    exact (hr k).mono (edgeSet_eq (N := N) k ▸ subset_iUnion _ _)
  have h4 := isVanishingOn_zero_iff.1 h3 p (tripleSet_eq (N := N) ▸ mem_iUnion.2 ⟨s, hp⟩)
  rw [Pi.sub_apply, triangleCochain, pieceCochain_apply pairwise_disjoint_triangleStar _ hp,
    sub_eq_zero] at h4
  have e0 := hval 0
  have e1 := hval 1
  have e2 := hval 2
  simp only [r, fstColour, sndColour, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e0 e1 e2 h4
  show τ s = e 0 _ _ + e 1 _ _ - e 2 _ _
  linarith

/-- Classes determine the alternating sums. -/
theorem HasTriangleData.signedSum_eq {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2}
    {τ τ' : Triangle N → ℚ} (h : HasTriangleData x τ) (h' : HasTriangleData x τ') :
    signedSum τ = signedSum τ' := by
  have h0 := h.add (h'.smul (-1))
  rw [neg_one_smul, add_neg_cancel, neg_one_smul] at h0
  have := h0.signedSum_eq_zero
  rw [map_add, map_neg] at this
  linarith

/-- **The integral over the surface.** -/
def totalDegree : singularCohomologyB ℚ (CyclicSurface N) ℚ 2 →ₗ[ℚ] ℚ where
  toFun x := signedSum (exists_triangleData x).choose
  map_add' x y := by
    rw [← map_add]
    exact (exists_triangleData (x + y)).choose_spec.signedSum_eq
      ((exists_triangleData x).choose_spec.add (exists_triangleData y).choose_spec)
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    exact (exists_triangleData (c • x)).choose_spec.signedSum_eq
      ((exists_triangleData x).choose_spec.smul c)

/-- The integral of a class with given numbers. -/
theorem totalDegree_eq {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2} {τ : Triangle N → ℚ}
    (h : HasTriangleData x τ) : totalDegree x = signedSum τ :=
  (exists_triangleData x).choose_spec.signedSum_eq h

/-- A class with integral zero is zero. -/
theorem eq_zero_of_totalDegree {x : singularCohomologyB ℚ (CyclicSurface N) ℚ 2}
    (h : totalDegree x = 0) : x = 0 :=
  (exists_triangleData x).choose_spec.eq_zero h

/-- **The numbers of a cup product** are products of numbers on adjacent edges. -/
theorem totalDegree_cup {x y : singularCohomologyB ℚ (CyclicSurface N) ℚ 1} {e e' : EdgeData N}
    (h : HasEdgeData x e) (h' : HasEdgeData y e') :
    totalDegree (cupProductB (LinearMap.mul ℚ ℚ) x y) = ∑ a, ∑ b, e 0 a b * defect e' (a, b) := by
  obtain ⟨φ, f, rfl, h1, h2⟩ := h
  obtain ⟨ψ, g, rfl, h1', h2'⟩ := h'
  set τ : Triangle N → ℚ := fun t =>
    e 0 (t.vertex 0) (t.vertex 1) * e' 1 (t.vertex 1) (t.vertex 2)
  have hdata : HasTriangleData (cupProductB (LinearMap.mul ℚ ℚ)
      (Submodule.Quotient.mk φ : singularCohomologyB ℚ (CyclicSurface N) ℚ 1)
      (Submodule.Quotient.mk ψ : singularCohomologyB ℚ (CyclicSurface N) ℚ 1)) τ := by
    rw [cupProductB_mk_mk]
    refine ⟨_, fun k => cochainCupAux (LinearMap.mul ℚ ℚ) 0 1 1 (f k) ψ.1,
      fun k => cochainCupAux (LinearMap.mul ℚ ℚ) 0 0 0 (edgeCochain k e) (g (sndColour k)),
      rfl, fun k => ?_, fun k => ?_, ?_⟩
    · have hleib := singularCoboundary_cochainCupAux (R := ℚ) (LinearMap.mul ℚ ℚ) 0 1 (f k) ψ.1
      rw [mem_singularCocycles_iff.1 ψ.2, map_zero, smul_zero, add_zero] at hleib
      have := (h1 k).cochainCupAux_left (LinearMap.mul ℚ ℚ) 1 2 ψ.1
      rw [LinearMap.map_sub₂] at this
      show IsVanishingOn (cochainCupAux (LinearMap.mul ℚ ℚ) 1 1 2 φ.1 ψ.1 -
        singularCoboundary ℚ (CyclicSurface N) ℚ (0 + 1) _) _
      rw [hleib]
      exact this
    · have hleib := singularCoboundary_cochainCupAux (R := ℚ) (LinearMap.mul ℚ ℚ) 0 0
        (edgeCochain k e) (g (sndColour k))
      rw [pow_zero, one_smul] at hleib
      have hA := (h2 k).cochainCupAux_left (LinearMap.mul ℚ ℚ) 1 1 ψ.1
      have hB := ((h1' (sndColour k)).mono (inter_subset_right :
        edgeSet k ⊆ colourSet (sndColour k))).cochainCupAux_right (LinearMap.mul ℚ ℚ) 0 1
          (edgeCochain k e)
      have hC := (isVanishingOn_coboundary_edgeCochain k e).cochainCupAux_left
        (LinearMap.mul ℚ ℚ) 0 1 (g (sndColour k))
      rw [LinearMap.map_sub₂, LinearMap.map_sub₂] at hA
      rw [map_sub] at hB
      show IsVanishingOn (_ - _ - singularCoboundary ℚ (CyclicSurface N) ℚ (0 + 0) _) _
      rw [hleib]
      have := (hA.add hB).sub hC
      convert this using 1
      abel
    · rw [isVanishingOn_zero_iff, tripleSet_eq]
      intro p hp
      obtain ⟨t, ht⟩ := mem_iUnion.1 hp
      have hmem := mem_edgeStar_of_mem_triangleStar ht
      have hg := isVanishingOn_zero_iff.1 (h2' 1) p
        (edgeSet_eq (N := N) 1 ▸ mem_iUnion.2 ⟨_, hmem 1⟩)
      have hz := (HasEdgeData.isEdgeCocycle ⟨φ, f, rfl, h1, h2⟩) t
      simp only [Pi.add_apply, Pi.sub_apply, cochainCupAux_zero_vertexAt, LinearMap.mul_apply']
      simp only [Pi.sub_apply, edgeCochain_apply 1 e' (hmem 1)] at hg
      rw [edgeCochain_apply 0 e (hmem 0), edgeCochain_apply 1 e (hmem 1),
        edgeCochain_apply 2 e (hmem 2), triangleCochain,
        pieceCochain_apply pairwise_disjoint_triangleStar _ ht]
      simp only [fstColour, sndColour, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, τ] at hg ⊢
      linear_combination e 0 (t.vertex 0) (t.vertex 1) * hg +
        (g 2 (SingularSimplex.vertexAt p)) * hz
  rw [totalDegree_eq hdata]
  show ∑ t, triangleSign t * τ t = _
  rw [sum_triangle]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [τ, triangleSign, defect, LinearMap.coe_mk, AddHom.coe_mk, Triangle.vertex,
    Triangle.level, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Bool.cond_true, Bool.cond_false, zero_sub]
  rw [show (1 : ZMod N) - a - b = -a - b + 1 by ring]
  ring

end Knot.CassonGordon.CyclicSurface
