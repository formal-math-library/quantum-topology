/-
The singular field of a triangulation, perturbed to an outward field with nondegenerate zeros.
-/
import Canon.Lemmas.EulerStructure.Correspondence.BarycentreIndex
import Canon.Lemmas.EulerStructure.Correspondence.Perturb
import Canon.Lemmas.EulerStructure.Quotient

/-!
# The zeros of the singular field

The singular field of a `C¹` triangulation of a compact manifold with boundary is tangent to the
boundary and vanishes at the barycentres only.  It is perturbed to a field which points outwards and
has one nondegenerate zero near every barycentre, whose index is the sign of the dimension of the
simplex.  So the zeros of the perturbed field are joined to the points of an Euler chain by short
paths.

## Main results

* `VectorFieldTrace.exists_isTraceable_singular`: the perturbed field.
-/

universe u

open Set Filter Bundle AbstractSimplicialComplex AlgebraicTopology SmoothEulerStructure Topology
  Topology.CWComplex
open scoped Manifold ContDiff

noncomputable section

namespace TriangulationB

/-- The zeros of the field `barycentreField` on a closed face are barycentres. -/
theorem exists_subset_of_barycentreField_eq_zero {n : ℕ} {t : Finset (Fin n)} {y : Fin n → ℝ}
    (hy : y ∈ closedFace t) (h : barycentreField y = 0) :
    ∃ s ⊆ t, s.Nonempty ∧ ∀ i, y i = if i ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  classical
  set Q := ∑ j, y j ^ 2
  set s := Finset.univ.filter fun i => y i ≠ 0 with hs
  have hval : ∀ i ∈ s, y i = Q := fun i hi => by
    have h1 := congrFun h i
    simp only [barycentreField, Pi.zero_apply, mul_eq_zero, sub_eq_zero] at h1
    exact (h1.resolve_left (Finset.mem_filter.1 hi).2).symm
  have hsum : (s.card : ℝ) * Q = 1 := by
    rw [← hy.1.2, ← Finset.sum_filter_ne_zero, ← hs, Finset.sum_congr rfl hval,
      Finset.sum_const, nsmul_eq_mul]
  refine ⟨s, fun i hi => mem_of_mem_closedFace_of_ne_zero hy (Finset.mem_filter.1 hi).2, ?_,
    fun i => ?_⟩
  · by_contra h0
    simp [Finset.not_nonempty_iff_eq_empty.1 h0] at hsum
  · split_ifs with hi
    · rw [hval i hi]
      exact eq_inv_of_mul_eq_one_right hsum
    · by_contra h0
      exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {T : TriangulationB M}

omit [IsManifold I 1 M] [ChartedSpace H M] in
/-- A point is the barycentre of at most one simplex. -/
theorem IsBarycentre.finset_eq {s t : Finset (Fin T.numVertices)} {x : M} (h : T.IsBarycentre s x)
    (hs : s ∈ T.complex.faces) (ht : t ∈ T.complex.faces) (h' : T.IsBarycentre t x) : s = t := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨z, hz, hzy⟩ := h'
  obtain rfl := T.toHomeomorph.injective hzy
  have hc : ∀ s ∈ T.complex.faces, (s.card : ℝ)⁻¹ ≠ 0 := fun s hs =>
    inv_ne_zero (by exact_mod_cast (T.nonempty_of_mem s hs).card_pos.ne')
  refine Finset.ext fun i => ?_
  have h1 := (hy i).symm.trans (hz i)
  by_cases h2 : i ∈ s <;> by_cases h3 : i ∈ t <;> simp only [h2, h3, if_true, if_false] at h1 ⊢
  · exact (hc s hs h1).elim
  · exact (hc t ht h1.symm).elim

omit [IsManifold I 1 M] [ChartedSpace H M] in
/-- A simplex has at most one barycentre. -/
theorem IsBarycentre.point_eq {s : Finset (Fin T.numVertices)} {x y : M} (h : T.IsBarycentre s x)
    (h' : T.IsBarycentre s y) : x = y := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := h'
  rw [Subtype.ext (funext fun i => (hx i).trans (hy i).symm)]

/-- The singular field vanishes at the barycentres only. -/
theorem IsOfClass.exists_isBarycentre_of_eq_zero (hT : T.IsOfClass I 1)
    {v : ∀ x : M, TangentSpace I x} (hv : T.IsCanonicalFieldOn I v univ) {x : M} (h : v x = 0) :
    ∃ s ∈ T.complex.faces, T.IsBarycentre s x := by
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
  obtain ⟨g, hg, hgc, hinj⟩ := hT.2 t ht
  have hL := ((hgc _ hyt).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  obtain ⟨h1, h2⟩ := barycentreField_direction hyt
  obtain ⟨s, hst, hs, hys⟩ := exists_subset_of_barycentreField_eq_zero hyt (hinj _ hyt _ hL _ h1 h2
    ((hv t ht g hg y hyt (mem_univ _) _ hL).symm.trans h))
  exact ⟨s, T.down_closed t ht s hst hs, y, hys, rfl⟩

/-- The singular field vanishes at the barycentres. -/
theorem IsOfClass.eq_zero_of_isBarycentre (hT : T.IsOfClass I 1)
    {v : ∀ x : M, TangentSpace I x} (hv : T.IsCanonicalFieldOn I v univ)
    {s : Finset (Fin T.numVertices)} {x : M} (h : T.IsBarycentre s x) : v x = 0 := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
  obtain ⟨g, hg, hgc, -⟩ := hT.2 t ht
  have hL := ((hgc _ hyt).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  rw [hv t ht g hg y hyt (mem_univ _) _ hL, barycentreField_eq_zero hy]
  exact map_zero _

/-- The singular field is tangent to the boundary. -/
theorem IsOfClass.apply_eq_zero_of_mem_boundary (hT : T.IsOfClass I 1)
    {v : ∀ x : M, TangentSpace I x} (hv : T.IsCanonicalFieldOn I v univ) {ℓ : E →L[ℝ] ℝ} {x : M}
    (hℓ : ∀ z ∈ range I, ℓ (extChartAt I x x) ≤ ℓ z) : ℓ (v x) = 0 := by
  classical
  obtain ⟨y, rfl⟩ := T.toHomeomorph.surjective x
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
  -- the simplex which has the point in its interior
  set s := t.filter fun i => (y : Fin T.numVertices → ℝ) i ≠ 0 with hs
  have hys : (y : Fin T.numVertices → ℝ) ∈ closedFace s := ⟨hyt.1, fun i hi => by
    by_contra h0
    exact hi (Finset.mem_filter.2 ⟨mem_of_mem_closedFace_of_ne_zero hyt h0, h0⟩)⟩
  have hsn : s.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := hys.1.2
    rw [Finset.sum_eq_zero fun i _ => hys.2 i (by simp [h0])] at h1
    exact zero_ne_one h1
  have hsT := T.down_closed t ht s (Finset.filter_subset _ _) hsn
  obtain ⟨g, hg, hgc, -⟩ := hT.2 s hsT
  have hL := ((hgc _ hys).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  rw [hv s hsT g hg y hys (mem_univ _) _ hL]
  refine apply_eq_zero_of_mem_faceDirection hys (fun i hi => ?_) hL ?_
    (barycentreField_direction hys)
  · exact (hys.1.1 i).lt_of_ne' (Finset.mem_filter.1 hi).2
  · rwa [hg y hys]

end TriangulationB

namespace VectorFieldTrace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- For a model which is a half-space, an outward vector remains outward if a vector tangent to the
boundary is added. -/
theorem isOutward_add {ℓ : E →L[ℝ] ℝ} (hI : range I = {y | 0 ≤ ℓ y}) {x : M} {v w : E}
    (hv : ℓ v = 0) (hw : IsOutward I x w) : IsOutward I x (v + w) := by
  filter_upwards [hw] with t ht
  have h1 : extChartAt I x x - t • (v + w) = extChartAt I x x - t • w - t • v := by module
  rw [h1, mem_interior_iff_mem_nhds]
  have h2 : Tendsto (· + t • v) (𝓝 (extChartAt I x x - t • w - t • v))
      (𝓝 (extChartAt I x x - t • w)) := Continuous.tendsto' (by fun_prop) _ _ (by module)
  filter_upwards [h2 (mem_interior_iff_mem_nhds.1 ht)] with z hz
  rw [mem_preimage, hI] at hz
  rw [hI]
  simpa [hv] using hz

variable [IsManifold I 1 M] [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
  {T : TriangulationB M}

/-- **The singular field perturbed.**  For every small number `η > 0` there is a traceable field
which off given neighbourhoods of the barycentres is the sum of the singular field and `η` times a
given outward field, and which has one zero near every barycentre. -/
theorem exists_isTraceable_singular (hT : T.IsOfClass I 1) {ℓ : E →L[ℝ] ℝ}
    (hI : range I = {y | 0 ≤ ℓ y}) {v w₀ : ∀ x : M, TangentSpace I x}
    (hvc : Continuous fun x => (⟨x, v x⟩ : TangentBundle I M)) (hv : T.IsCanonicalFieldOn I v univ)
    (hw₀ : Continuous fun x => (⟨x, w₀ x⟩ : TangentBundle I M))
    (hw₀b : ∀ x ∈ I.boundary M, IsOutward I x (w₀ x)) {b : Finset (Fin T.numVertices) → M}
    (hb : ∀ s ∈ T.complex.faces, T.IsBarycentre s (b s)) {O : Finset (Fin T.numVertices) → Set M}
    (hO : ∀ s ∈ T.complex.faces, O s ∈ 𝓝 (b s)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ (w : ∀ x : M, TangentSpace I x)
      (p : Finset (Fin T.numVertices) → M), IsTraceable I w ∧
      (∀ x, (∀ s ∈ T.complex.faces, x ∉ O s) → w x = v x + η • w₀ x) ∧
      (∀ s ∈ T.complex.faces, p s ∈ O s ∧ index I w (p s) = (-1) ^ (s.card + 1)) ∧
      (∀ x, w x = 0 → ∃ s ∈ T.complex.faces, x = p s) ∧
      ∃ q ∈ carriedChains (⋃ s ∈ T.complex.faces, O s) 1, ((intChains M).d 1 0).hom q =
        zeroChain I w - ∑ᶠ s ∈ T.complex.faces, (-1 : ℤ) ^ (s.card + 1) • pointChain (b s) := by
  classical
  have hbd : ∀ x ∈ I.boundary M, ∀ z ∈ range I, ℓ (extChartAt I x x) ≤ ℓ z := fun x hx z hz => by
    rw [apply_extChartAt_eq_zero hI (mem_extChartAt_source x) hx]
    rwa [hI] at hz
  have := Fintype.ofFinite T.complex.faces
  let β : T.complex.faces → M := fun s => b s
  have hinj : Function.Injective β := fun s t hst =>
    Subtype.ext ((hb s s.2).finset_eq s.2 t.2 (by
      rw [show b s = b t from hst]
      exact hb t t.2))
  have hJ : ∀ s : T.complex.faces, ∃ J : E →L[ℝ] E, J.det = (-1) ^ (s.1.card + 1) ∧
      (β s ∈ I.boundary M → ∀ h, ℓ (J h) = ℓ h) ∧
      ∀ᶠ x in 𝓝 (β s), x ≠ β s → ∀ a ∈ Icc (0 : ℝ) 1,
        (1 - a) • tangentCoordChange I x (β s) x (v x) +
          a • J (extChartAt I (β s) x - extChartAt I (β s) (β s)) ≠ 0 := by
    rintro ⟨s, hs⟩
    obtain ⟨S, hS, hSℓ, hSJ⟩ := hT.exists_submodule_barycentre hv hs (hb s hs)
    obtain ⟨J, hJ1, hJ2, hJ3⟩ := TriangulationB.exists_reflection S
    refine ⟨J, ?_, fun hb h => ?_, hSJ J hJ1 hJ2⟩
    · rw [hJ3, ← hS, pow_succ, pow_succ]
      ring
    · have h1 := hSℓ ℓ (hbd _ hb) _ (hJ2 h)
      rwa [map_sub, sub_eq_zero] at h1
  choose J hJ1 hJ2 hJ3 using hJ
  let J' : M → E →L[ℝ] E := Function.extend β J 0
  have hJ' : ∀ s, J' (β s) = J s := fun s => hinj.extend_apply J 0 s
  let O' : M → Set M := Function.extend β (fun s => O s) fun _ => univ
  have hO' : ∀ s, O' (β s) = O s := fun s => hinj.extend_apply _ _ s
  let Z : Finset M := Finset.univ.image β
  have hZ : ∀ {P : M → Prop}, (∀ x ∈ Z, P x) ↔ ∀ s, P (β s) := fun {P} => by
    simp only [Z, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
  have hsign : ∀ s, (SignType.sign (J s).det : ℤ) = (-1) ^ (s.1.card + 1) := fun s => by
    rw [hJ1]
    rcases Nat.even_or_odd (s.1.card + 1) with h | h <;> simp [h.neg_one_pow]
  have hsum : ∑ x ∈ Z, (SignType.sign (J' x).det : ℤ) • pointChain x =
      ∑ᶠ s ∈ T.complex.faces, (-1 : ℤ) ^ (s.card + 1) • pointChain (b s) := by
    rw [Finset.sum_image hinj.injOn, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun s _ => by rw [hJ', hsign]
  have hU : ⋃ x ∈ Z, O' x = ⋃ s ∈ T.complex.faces, O s := by
    rw [Finset.set_biUnion_finset_image]
    simp [hO', iUnion_subtype]
  have key := exists_isTraceable_perturbation hI hvc hw₀ (fun η hη x hx => isOutward_add hI
    (hT.apply_eq_zero_of_mem_boundary hv (hbd x hx)) ((hw₀b x hx).smul hη)) (Z := Z) (J := J')
    (fun x hx => ?_) (hZ.2 fun s => ?_) (hZ.2 fun s => ?_) (hZ.2 fun s => ?_) (O := O')
    (hZ.2 fun s => ?_)
  · filter_upwards [key] with η hη
    obtain ⟨w, p, h1, h2, h3, h4, h5⟩ := hη
    rw [hU, hsum] at h5
    refine ⟨w, fun s => p (b s), h1, fun x hx => h2 x (hZ.2 fun s => ?_), fun s hs => ?_,
      fun x hx => ?_, h5⟩
    · rw [hO']
      exact hx s s.2
    · have h6 := hZ.1 h3 ⟨s, hs⟩
      rw [hO', hJ', hsign] at h6
      exact h6
    · obtain ⟨y, hy, rfl⟩ := h4 x hx
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨s, s.2, rfl⟩
  · obtain ⟨s, hs, hsx⟩ := hT.exists_isBarycentre_of_eq_zero hv hx
    exact Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, (hb s hs).point_eq hsx⟩
  · rw [hJ']
    exact hJ3 s
  · rw [hJ', hJ1]
    exact pow_ne_zero _ (by norm_num)
  · rw [hJ']
    exact hJ2 s
  · rw [hO']
    exact hO s s.2

section Cells

variable {X : Type u} [TopologicalSpace X] {T : TriangulationB X} [cw : CWComplex (univ : Set X)]

/-- The alternating sum of the barycentres over the cells is the one over the simplices. -/
theorem signedCellSum_eq_finsum_faces
    (hcell : ∀ n (i : cell (univ : Set X) n), ∃ s ∈ T.complex.faces,
      s.card = n.succ ∧ closedCell n i = T.simplex s)
    (hface : ∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (univ : Set X) n),
      s.card = n.succ ∧ closedCell n i = T.simplex s) {p : (Σ n, cell (univ : Set X) n) → X}
    (hpo : ∀ c, p c ∈ openCell c.1 c.2)
    (hp : ∀ (c : Σ n, cell (univ : Set X) n) (s : Finset (Fin T.numVertices)),
      s ∈ T.complex.faces → closedCell c.1 c.2 = T.simplex s → T.IsBarycentre s (p c))
    {b : Finset (Fin T.numVertices) → X} (hb : ∀ s ∈ T.complex.faces, T.IsBarycentre s (b s)) :
    signedCellSum (fun c => pointChain (p c)) =
      ∑ᶠ s ∈ T.complex.faces, (-1 : ℤ) ^ (s.card + 1) • pointChain (b s) := by
  choose σ hσ hσn hσc using fun c : Σ n, cell (univ : Set X) n => hcell c.1 c.2
  let e : (Σ n, cell (univ : Set X) n) → T.complex.faces := fun c => ⟨σ c, hσ c⟩
  have he : Function.Bijective e := by
    refine ⟨fun c c' h => ?_, fun s => ?_⟩
    · have h1 : σ c = σ c' := congrArg Subtype.val h
      have h2 := (hp c _ (hσ c) (hσc c)).point_eq (h1 ▸ hp c' _ (hσ c') (hσc c'))
      by_contra hne
      exact Set.disjoint_left.1 (RelCWComplex.disjoint_openCell_of_ne (C := (univ : Set X)) hne)
        (hpo c) (h2 ▸ hpo c')
    · obtain ⟨n, i, -, hi⟩ := hface s s.2
      exact ⟨⟨n, i⟩, Subtype.ext ((hp ⟨n, i⟩ _ (hσ _) (hσc _)).finset_eq (hσ _) s.2
        (hp ⟨n, i⟩ s s.2 hi))⟩
  rw [signedCellSum_eq_finsum, ← finsum_set_coe_eq_finsum_mem,
    ← finsum_comp_equiv (Equiv.ofBijective e he)]
  refine finsum_congr fun c => ?_
  have h1 : p c = b (σ c) := (hp c _ (hσ c) (hσc c)).point_eq (hb _ (hσ c))
  show _ = (-1 : ℤ) ^ ((σ c).card + 1) • pointChain (b (σ c))
  rw [hσn c, ← h1, pow_succ, pow_succ]
  simp

/-- The boundary of an Euler chain whose points are the barycentres, as a sum over the simplices. -/
theorem d_chain_eq_finsum_faces [fin : CWComplex.Finite (univ : Set X)]
    (hcell : ∀ n (i : cell (univ : Set X) n), ∃ s ∈ T.complex.faces,
      s.card = n.succ ∧ closedCell n i = T.simplex s)
    (hface : ∀ s ∈ T.complex.faces, ∃ (n : ℕ) (i : cell (univ : Set X) n),
      s.card = n.succ ∧ closedCell n i = T.simplex s) {ξ : EulerChain X}
    (hξ : ∀ (c : Σ n, cell (univ : Set X) n) (s : Finset (Fin T.numVertices)),
      s ∈ T.complex.faces → closedCell c.1 c.2 = T.simplex s → T.IsBarycentre s (ξ.point c))
    {b : Finset (Fin T.numVertices) → X} (hb : ∀ s ∈ T.complex.faces, T.IsBarycentre s (b s)) :
    ((intChains X).d 1 0).hom ξ.chain =
      ∑ᶠ s ∈ T.complex.faces, (-1 : ℤ) ^ (s.card + 1) • pointChain (b s) :=
  ξ.d_chain.trans (signedCellSum_eq_finsum_faces hcell hface ξ.point_mem hξ hb)

end Cells

end VectorFieldTrace
