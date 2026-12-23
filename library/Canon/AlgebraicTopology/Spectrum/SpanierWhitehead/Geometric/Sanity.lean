import Canon.AlgebraicTopology.Spectrum.SpanierWhitehead.Geometric
import Canon.Lemmas.ComplementaryLemmas.DerivedCollapse
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Homotopy.Affine

section

universe u v

open CategoryTheory Topology

namespace AbstractSimplicialComplex

open ComplementaryLemmas.DerivedCollapse DefectTQFT Published2.SimplicialNeighbourhood

/-- The path `0 — 1 — 2`: simplices the nonempty subsets of `{0, 1}` or of `{1, 2}`. -/
def pathThree : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1} ∨ s ⊆ {1, 2})}
  isRelLowerSet_faces := fun _ ⟨hs, h⟩ =>
    ⟨hs, fun _ hts hne => ⟨hne, h.imp (le_trans hts) (le_trans hts)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩

/-- The subcomplex consisting of the vertex `0` alone. -/
def vertexZero : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s = {0}}
  isRelLowerSet_faces := fun s (hs : s = {0}) => by
    subst hs
    exact ⟨Finset.singleton_nonempty 0, fun t hts hne =>
      (Finset.subset_singleton_iff.1 hts).resolve_left hne.ne_empty⟩

/-- The vertices of the barycentric subdivision are the simplices. -/
theorem singleton_mem_subdivision {V : Type u} {K : PreAbstractSimplicialComplex V} {s : Finset V} :
    {s} ∈ (barycentricSubdivision K).faces ↔ s ∈ K.faces :=
  ⟨fun h => h.2.1 s (Finset.mem_singleton_self s), fun h => ⟨Finset.singleton_nonempty s,
    fun _ hu => Finset.mem_singleton.1 hu ▸ h, by simp⟩⟩

/-- The regular neighbourhood of the empty subcomplex is empty.
Catalogue: ht-con-regular-neighborhood. -/
theorem regularNeighborhood_bot {V : Type u} (K : AbstractSimplicialComplex V) :
    K.regularNeighborhood ⊥ = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨-, -, -, -, c, -, hc⟩
  have h := singleton_mem_subdivision.1 hc
  obtain ⟨s, hs⟩ := h.1
  exact (h.2.1 s hs).elim

/-- A subcomplex `L ≤ K`, subdivided twice, lies in its regular neighbourhood, and this lies in the
second subdivision of `K`.
Catalogue: ht-con-regular-neighborhood. -/
theorem le_regularNeighborhood {V : Type u} (K : AbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex V) (hL : L ≤ K.toPreAbstractSimplicialComplex) :
    barycentricSubdivision (barycentricSubdivision L) ≤ K.regularNeighborhood L ∧
      K.regularNeighborhood L ≤ barycentricSubdivision
        (barycentricSubdivision K.toPreAbstractSimplicialComplex) := by
  refine ⟨fun c hc => ⟨hc.1, c, ⟨hc.1, fun d hd => ?_, hc.2.2⟩, subset_rfl, ?_⟩, ?_⟩
  · exact ⟨(hc.2.1 d hd).1, fun s hs => hL ((hc.2.1 d hd).2.1 s hs), (hc.2.1 d hd).2.2⟩
  · exact hc.1.imp fun s hs => ⟨hs, singleton_mem_subdivision.2 (hc.2.1 s hs)⟩
  · rintro c ⟨hc, d, hd, hcd, -⟩
    exact (PreAbstractSimplicialComplex.isRelLowerSet_faces _ hd).2 hcd hc

/-- **The regular neighbourhood collapses onto the subcomplex**, `N(L) ↘ L`, where `L` is subdivided
twice.  As in the source, `K` may be infinite: only finitely many of its simplices meet `L`.
Catalogue: ht-con-regular-neighborhood. -/
theorem collapses_regularNeighborhood {V : Type u} (K : AbstractSimplicialComplex V)
    (L : PreAbstractSimplicialComplex V) (hL : L ≤ K.toPreAbstractSimplicialComplex)
    (hfin : {s ∈ K.faces | ∃ v ∈ s, {v} ∈ L.faces}.Finite) :
    Collapses (K.regularNeighborhood L) (barycentricSubdivision (barycentricSubdivision L)) := by
  classical
  -- the finite complex `M` of the faces of the simplices that meet `L` has the same neighbourhood
  set M := neighbourhood K.toPreAbstractSimplicialComplex L with hM
  have hmeet {s : Finset V} (hs : s ∈ L.faces) : ∃ v ∈ s, {v} ∈ L.faces :=
    (L.isRelLowerSet_faces hs).1.imp fun v hv => ⟨hv, (L.isRelLowerSet_faces hs).2
      (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)⟩
  have hLM : L ≤ M := fun s hs => ⟨(L.isRelLowerSet_faces hs).1, s, hL hs, subset_rfl, hmeet hs⟩
  have hMK : M ≤ K.toPreAbstractSimplicialComplex := fun s ⟨hs, t, ht, hst, _⟩ =>
    (K.isRelLowerSet_faces ht).2 hst hs
  have hMfin : M.faces.Finite := by
    refine (hfin.biUnion fun s _ => s.powerset.finite_toSet).subset ?_
    rintro s ⟨-, t, ht, hst, hv⟩
    exact Set.mem_biUnion (show t ∈ {s ∈ K.faces | ∃ v ∈ s, {v} ∈ L.faces} from ⟨ht, hv⟩)
      (Finset.mem_coe.2 (Finset.mem_powerset.2 hst))
  have hsd {A B : PreAbstractSimplicialComplex V} (h : A ≤ B) :
      barycentricSubdivision A ≤ barycentricSubdivision B :=
    fun c hc => ⟨hc.1, fun s hs => h (hc.2.1 s hs), hc.2.2⟩
  have h1 : K.regularNeighborhood L = neighbourhood
      (barycentricSubdivision (barycentricSubdivision M))
      (barycentricSubdivision (barycentricSubdivision L)) := by
    rw [regularNeighborhood, neighbourhood_eq_chains (hsd hL), neighbourhood_eq_chains (hsd hLM)]
    congr 1
    ext c
    refine ⟨fun ⟨hc, s, hs, hsL⟩ => ⟨⟨hc.1, fun t ht => ?_, hc.2.2⟩, s, hs, hsL⟩,
      fun ⟨hc, h⟩ => ⟨hsd hMK hc, h⟩⟩
    have hsL := singleton_mem_subdivision.1 hsL
    refine ⟨(K.isRelLowerSet_faces (hc.2.1 t ht)).1, ?_⟩
    rcases hc.2.2.total hs ht with h | h
    · obtain ⟨v, hv, hvL⟩ := hmeet hsL
      exact ⟨t, hc.2.1 t ht, subset_rfl, v, h hv, hvL⟩
    · exact ⟨s, hL hsL, h, hmeet hsL⟩
  rw [h1]
  exact collapses_secondNeighbourhood hMfin hLM

/-- In the path `0 — 1 — 2`, the regular neighbourhood of the vertex `0` contains the first quarter
of the edge `{0, 1}`: it is more than the subcomplex itself.
Catalogue: ht-con-regular-neighborhood. -/
theorem quarter_mem_regularNeighborhood_vertexZero :
    ({{{0}}, {{0}, {0, 1}}} : Finset (Finset (Finset (Fin 3)))) ∈
      (pathThree.regularNeighborhood vertexZero).faces := by
  refine ⟨by decide, _, ⟨by decide, ?_, ?_⟩, subset_rfl, {{0}}, by decide, ?_⟩
  · have h0 : ({0} : Finset (Fin 3)) ∈ pathThree.faces := ⟨by decide, Or.inl (by decide)⟩
    have h1 : ({0, 1} : Finset (Fin 3)) ∈ pathThree.faces := ⟨by decide, Or.inl (by decide)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨singleton_mem_subdivision.2 h0, by decide, ?_, ?_⟩
    · simpa using ⟨h0, h1⟩
    · rw [Finset.coe_pair]
      exact IsChain.pair (by decide)
  · rw [Finset.coe_pair]
    exact IsChain.pair (by decide)
  · exact singleton_mem_subdivision.2 (singleton_mem_subdivision.2 rfl)

/-- In the path `0 — 1 — 2`, the regular neighbourhood of the vertex `0` does not reach the middle
of the edge `{0, 1}`.
Catalogue: ht-con-regular-neighborhood. -/
theorem middle_notMem_regularNeighborhood_vertexZero :
    ({{{0, 1}}} : Finset (Finset (Finset (Fin 3)))) ∉
      (pathThree.regularNeighborhood vertexZero).faces := by
  rintro ⟨-, c, hc, hsub, d, hd, hd0⟩
  have h1 := hc.2.2.total (hsub (Finset.mem_singleton_self _)) hd
  have h2 := (singleton_mem_subdivision.1 hd0).2.1
  have h3 : d = {{0}} := by
    refine (Finset.subset_singleton_iff.1 fun s hs => ?_).resolve_left
      (singleton_mem_subdivision.1 hd0).1.ne_empty
    exact Finset.mem_singleton.2 (h2 s hs)
  rw [h3] at h1
  revert h1
  decide

end AbstractSimplicialComplex

namespace GeometricSpanierWhiteheadDual

variable {n : ℕ} {X : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)}

/-- The dual of the whole sphere is empty: `D_n S^{n+1} = ∅`.
Catalogue: ht-con-spanier-whitehead-dual. -/
theorem carrier_eq_empty_of_univ (D : GeometricSpanierWhiteheadDual n Set.univ) :
    D.carrier = ∅ := by
  simpa using D.subset_compl

/-- If `X` is not the whole sphere, its dual is nonempty.
Catalogue: ht-con-spanier-whitehead-dual. -/
theorem carrier_nonempty (D : GeometricSpanierWhiteheadDual n X) (hX : X ≠ Set.univ) :
    D.carrier.Nonempty := by
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem X).1 hX
  exact ⟨(D.retraction ⟨p, hp⟩).1.1, (D.retraction ⟨p, hp⟩).2⟩

/-- `D_nX` is homotopy equivalent to `S^{n+1} − X`, by the inclusion.
Catalogue: ht-con-spanier-whitehead-dual. -/
theorem nonempty_homotopyEquiv (D : GeometricSpanierWhiteheadDual n X) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(Subtype.val ⁻¹' D.carrier : Set ↥Xᶜ) ↥Xᶜ) := by
  have hr : D.retraction.comp ((ContinuousMap.id ↥Xᶜ).restrict (Subtype.val ⁻¹' D.carrier)) =
      ContinuousMap.id _ :=
    ContinuousMap.ext fun d => Subtype.ext (D.homotopy.fst_eq_snd d.2).symm
  exact ⟨⟨(ContinuousMap.id ↥Xᶜ).restrict (Subtype.val ⁻¹' D.carrier), D.retraction,
    by rw [hr], ⟨D.homotopy.toHomotopy.symm⟩⟩⟩

end GeometricSpanierWhiteheadDual

noncomputable section

namespace GeometricSpanierWhiteheadDual

open AbstractSimplicialComplex

section Coords

variable {V : Type} (K : AbstractSimplicialComplex V)

open Classical in
/-- Barycentric coordinates in `ℝ^V` of a point of `⊔_σ Δ^σ`, extended by zero. -/
noncomputable def coords (a : K.SimplexSum) (v : V) : ℝ :=
  if h : v ∈ a.1.1 then a.2.1 ⟨v, h⟩ else 0

theorem coords_of_mem (a : K.SimplexSum) {v : V} (h : v ∈ a.1.1) :
    coords K a v = a.2.1 ⟨v, h⟩ := dif_pos h

theorem coords_of_not_mem (a : K.SimplexSum) {v : V} (h : v ∉ a.1.1) :
    coords K a v = 0 := dif_neg h

theorem coords_nonneg (a : K.SimplexSum) (v : V) : 0 ≤ coords K a v := by
  by_cases h : v ∈ a.1.1
  · rw [coords_of_mem K a h]; exact a.2.2.1 _
  · rw [coords_of_not_mem K a h]

theorem sum_coords (a : K.SimplexSum) : ∑ v ∈ a.1.1, coords K a v = 1 := by
  rw [← Finset.sum_coe_sort a.1.1, ← a.2.2.2]
  exact Finset.sum_congr rfl fun i _ => coords_of_mem K a i.2

open Classical in
/-- The support of a point: the vertices with nonzero coordinate. -/
noncomputable def supp (a : K.SimplexSum) : Finset V :=
  a.1.1.filter fun v => coords K a v ≠ 0

theorem supp_nonempty (a : K.SimplexSum) : (supp K a).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, supp, Finset.filter_eq_empty_iff] at h
  have := sum_coords K a
  rw [Finset.sum_eq_zero fun v hv => not_not.1 (h hv)] at this
  exact zero_ne_one this

/-- The same point, seen in the simplex of its support. -/
noncomputable def suppPt (a : K.SimplexSum) : K.SimplexSum :=
  ⟨⟨supp K a, (K.isRelLowerSet_faces a.1.2).2 (Finset.filter_subset _ _) (supp_nonempty K a)⟩,
    ⟨fun u => coords K a u.1, fun u => coords_nonneg K a u.1, by
      show ∑ u : supp K a, coords K a u = 1
      rw [Finset.sum_coe_sort (supp K a) (coords K a), supp, Finset.sum_filter_ne_zero]
      exact sum_coords K a⟩⟩

theorem rel_suppPt (a b : K.SimplexSum) (h : coords K a = coords K b) :
    K.FaceRel (suppPt K a) b := by
  refine ⟨fun v hv => ?_, fun w => ⟨fun hw => ?_, fun hw => ?_⟩⟩
  · have hv' := (Finset.mem_filter.1 hv).2
    rw [h] at hv'
    by_contra hb
    exact hv' (coords_of_not_mem K b hb)
  · show b.2.1 w = coords K a w.1
    rw [h, coords_of_mem K b w.2]
  · rw [show b.2.1 w = coords K b w.1 from (coords_of_mem K b w.2).symm, ← h]
    by_contra hne
    refine hw (Finset.mem_filter.2 ⟨?_, hne⟩)
    by_contra ha
    exact hne (coords_of_not_mem K a ha)

/-- The barycentric coordinate map `|K| → ℝ^V`. -/
noncomputable def coordMap : K.realization → V → ℝ :=
  Quot.lift (coords K) fun a b h => funext fun v => by
    by_cases hb : v ∈ b.1.1
    · rw [coords_of_mem K b hb]
      by_cases ha : v ∈ a.1.1
      · rw [coords_of_mem K a ha, (h.2 ⟨v, hb⟩).1 ha]
      · rw [coords_of_not_mem K a ha, (h.2 ⟨v, hb⟩).2 ha]
    · rw [coords_of_not_mem K b hb, coords_of_not_mem K a fun ha => hb (h.1 ha)]

theorem continuous_coordMap : Continuous (coordMap K) :=
  continuous_quot_lift _ <| continuous_sigma fun σ => continuous_pi fun v => by
    by_cases h : v ∈ σ.1
    · exact ((continuous_apply (⟨v, h⟩ : σ.1)).comp continuous_subtype_val).congr
        fun x => (coords_of_mem K ⟨σ, x⟩ h).symm
    · exact continuous_const.congr fun x => (coords_of_not_mem K ⟨σ, x⟩ h).symm

theorem coordMap_injective : Function.Injective (coordMap K) := by
  rintro ⟨a⟩ ⟨b⟩ hab
  exact (Quot.sound (rel_suppPt K a a rfl)).symm.trans (Quot.sound (rel_suppPt K a b hab))

open Classical in
/-- The vertex `v` as a point of `|K|`. -/
noncomputable def vtx (v : V) : K.realization :=
  Quot.mk K.FaceRel ⟨⟨{v}, K.singleton_mem v⟩,
    ⟨Pi.single ⟨v, Finset.mem_singleton_self v⟩ 1, single_mem_stdSimplex ℝ _⟩⟩

open Classical in
theorem coordMap_vtx (v u : V) : coordMap K (vtx K v) u = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst h; simp [coordMap, vtx, coords]
  · simp [coordMap, vtx, coords, h]

/-- The points of the simplex of the face `{v}` are the vertex `v`. -/
theorem image_singleton_face (v : V) :
    Quot.mk K.FaceRel '' (Sigma.fst ⁻¹' {(⟨{v}, K.singleton_mem v⟩ : K.faces)}) =
      {vtx K v} := by
  classical
  ext p
  refine ⟨?_, fun hp => ⟨_, rfl, hp.symm⟩⟩
  rintro ⟨a, ha, rfl⟩
  have ha : a.1.1 = {v} := congrArg Subtype.val (Set.mem_singleton_iff.1 ha)
  refine coordMap_injective K (funext fun u => ?_)
  rw [coordMap_vtx]
  show coords K a u = _
  split_ifs with hu
  · subst hu
    have hs := sum_coords K a
    rwa [ha, Finset.sum_singleton] at hs
  · exact coords_of_not_mem K a (by rw [ha, Finset.mem_singleton]; exact hu)

end Coords

/-- The boundary `∂Δ²` of the triangle: the nonempty proper subsets of `Fin 3`. -/
def circleComplex : AbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := fun _ ⟨hs, h⟩ =>
    ⟨hs, fun _ hts hne => ⟨hne, fun e => h (Finset.univ_subset_iff.1 (e ▸ hts))⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩

/-- The unit circle `S¹ ⊆ ℝ²`. -/
abbrev CircleR2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The linear map `ℝ³ → ℝ²`, `x ↦ (x₀ - x₁, x₀ + x₁ - 2x₂)`, injective on `x₀ + x₁ + x₂ = 0`. -/
noncomputable def planeMap (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 - x 1, x 0 + x 1 - 2 * x 2]

theorem planeMap_apply_zero (x : Fin 3 → ℝ) : planeMap x 0 = x 0 - x 1 := rfl

theorem planeMap_apply_one (x : Fin 3 → ℝ) : planeMap x 1 = x 0 + x 1 - 2 * x 2 := rfl

theorem continuous_planeMap : Continuous planeMap := by
  unfold planeMap
  fun_prop

/-- The coordinates of a point of `|∂Δ²|`: nonnegative, summing to `1`, one of them zero. -/
theorem coordMap_spec (p : circleComplex.realization) :
    (∀ i, 0 ≤ coordMap circleComplex p i) ∧
      coordMap circleComplex p 0 + coordMap circleComplex p 1 + coordMap circleComplex p 2 = 1 ∧
      ∃ j, coordMap circleComplex p j = 0 := by
  induction p using Quot.ind with | mk a => ?_
  refine ⟨coords_nonneg _ a, ?_, ?_⟩
  · have hs := sum_coords _ a
    rw [Finset.sum_subset (Finset.subset_univ a.1.1)
      fun v _ hv => coords_of_not_mem _ a hv] at hs
    rw [Fin.sum_univ_three] at hs
    exact hs
  · obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, j ∉ a.1.1 := by
      by_contra h
      push Not at h
      exact a.1.2.2 (Finset.eq_univ_of_forall fun j => h j (Finset.mem_univ j))
    exact ⟨j, coords_of_not_mem _ a hj⟩

theorem planeMap_ne_zero (x : Fin 3 → ℝ) (hs : x 0 + x 1 + x 2 = 1) (hz : ∃ j, x j = 0) :
    planeMap x ≠ 0 := by
  intro h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [planeMap_apply_zero, planeMap_apply_one, PiLp.zero_apply] at h0 h1
  obtain ⟨j, hj⟩ := hz
  fin_cases j <;> simp at hj <;> linarith

/-- Radial projection of `|∂Δ²|` onto `S¹`. -/
noncomputable def circleFun (p : circleComplex.realization) : CircleR2 :=
  ⟨‖planeMap (coordMap circleComplex p)‖⁻¹ • planeMap (coordMap circleComplex p), by
    obtain ⟨-, hs, hz⟩ := coordMap_spec p
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (planeMap_ne_zero _ hs hz)⟩

theorem continuous_circleFun : Continuous circleFun := by
  have hq : Continuous fun p => planeMap (coordMap circleComplex p) :=
    continuous_planeMap.comp (continuous_coordMap _)
  refine Continuous.subtype_mk (((continuous_norm.comp hq).inv₀ fun p => ?_).smul hq) _
  obtain ⟨-, hs, hz⟩ := coordMap_spec p
  exact norm_ne_zero_iff.2 (planeMap_ne_zero _ hs hz)

/-- Two points of the boundary of `Δ²` with positively proportional images in the plane are
equal. -/
theorem eq_of_planeMap_eq_smul (x y : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    (hxs : x 0 + x 1 + x 2 = 1) (hys : y 0 + y 1 + y 2 = 1) (hxz : ∃ i, x i = 0)
    (hyz : ∃ j, y j = 0) (l : ℝ) (hl : 0 < l) (h1 : x 0 - x 1 = l * (y 0 - y 1))
    (h2 : x 0 + x 1 - 2 * x 2 = l * (y 0 + y 1 - 2 * y 2)) : x = y := by
  set μ := x 0 - l * y 0 with hμ
  have e : ∀ k, x k = l * y k + μ := by
    intro k
    fin_cases k
    · simp [hμ]
    · simp only [Fin.mk_one]; linear_combination -h1
    · show x 2 = l * y 2 + μ
      linear_combination (-h2 - h1) / 2
  have hsum : 1 = l + 3 * μ := by
    linear_combination e 0 + e 1 + e 2 - hxs + l * hys
  obtain ⟨j, hj⟩ := hyz
  obtain ⟨i, hi⟩ := hxz
  have hμ0 : 0 ≤ μ := by have := e j; rw [hj, mul_zero, zero_add] at this; rw [← this]; exact hx0 j
  have hμ1 : μ ≤ 0 := by
    have := e i; rw [hi] at this; nlinarith [mul_nonneg hl.le (hy0 i)]
  have hμ' : μ = 0 := le_antisymm hμ1 hμ0
  have hl1 : l = 1 := by linarith
  funext k
  rw [e k, hμ', hl1, one_mul, add_zero]

theorem circleFun_injective : Function.Injective circleFun := by
  intro p p' h
  obtain ⟨hx0, hxs, hxz⟩ := coordMap_spec p
  obtain ⟨hy0, hys, hyz⟩ := coordMap_spec p'
  set q := planeMap (coordMap circleComplex p)
  set q' := planeMap (coordMap circleComplex p')
  have hq : q ≠ 0 := planeMap_ne_zero _ hxs hxz
  have hq' : q' ≠ 0 := planeMap_ne_zero _ hys hyz
  have h : ‖q‖⁻¹ • q = ‖q'‖⁻¹ • q' := congrArg Subtype.val h
  have hqq : q = (‖q‖ * ‖q'‖⁻¹) • q' := by
    rw [mul_smul, ← h, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]
  have hl : 0 < ‖q‖ * ‖q'‖⁻¹ :=
    mul_pos (norm_pos_iff.2 hq) (inv_pos.2 (norm_pos_iff.2 hq'))
  have h1 := congrArg (· 0) hqq
  have h2 := congrArg (· 1) hqq
  simp only [PiLp.smul_apply, smul_eq_mul, q, q', planeMap_apply_zero, planeMap_apply_one]
    at h1 h2
  exact coordMap_injective _ (eq_of_planeMap_eq_smul _ _ hx0 hy0 hxs hys hxz hyz _ hl h1 h2)

/-- A point of `|∂Δ²|` with prescribed coordinates. -/
noncomputable def ptOfCoords (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxs : x 0 + x 1 + x 2 = 1)
    (i : Fin 3) (hi : x i = 0) : circleComplex.realization :=
  Quot.mk _ ⟨⟨Finset.univ.erase i,
      ⟨i + 1, Finset.mem_erase.2 ⟨by fin_cases i <;> decide, Finset.mem_univ _⟩⟩,
      fun h => Finset.notMem_erase i Finset.univ (h.symm ▸ Finset.mem_univ i)⟩,
    ⟨fun u => x u.1, fun u => hx0 u.1, by
      show ∑ u : (Finset.univ.erase i : Finset (Fin 3)), x u = 1
      rw [Finset.sum_coe_sort, Finset.sum_erase _ hi]
      simpa [Fin.sum_univ_three] using hxs⟩⟩

theorem coordMap_ptOfCoords (x : Fin 3 → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxs : x 0 + x 1 + x 2 = 1)
    (i : Fin 3) (hi : x i = 0) : coordMap circleComplex (ptOfCoords x hx0 hxs i hi) = x := by
  funext u
  show coords _ _ u = x u
  by_cases hu : u = i
  · subst hu
    rw [coords_of_not_mem _ _ (Finset.notMem_erase u _), hi]
  · exact coords_of_mem _ _ (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩)

theorem circleFun_surjective : Function.Surjective circleFun := by
  intro z
  set z0 := z.1 0
  set z1 := z.1 1
  let w : Fin 3 → ℝ := ![(z1 / 3 + z0) / 2, (z1 / 3 - z0) / 2, -z1 / 3]
  set m := max (-w 0) (max (-w 1) (-w 2)) with hm
  have hz : ¬ (z0 = 0 ∧ z1 = 0) := by
    rintro ⟨h0, h1⟩
    have : z.1 = 0 := by
      ext k; fin_cases k
      · exact h0
      · exact h1
    have hn := norm_eq_of_mem_sphere z
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  have hmpos : 0 < m := by
    by_contra hle
    push Not at hle
    have a0 : -w 0 ≤ m := le_max_left _ _
    have a1 : -w 1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have a2 : -w 2 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at a0 a1 a2
    exact hz ⟨by linarith, by linarith⟩
  let x : Fin 3 → ℝ := fun i => 1 / 3 + w i / (3 * m)
  have hx0 : ∀ i, 0 ≤ x i := by
    intro i
    have hi : -w i ≤ m := by
      fin_cases i
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    show 0 ≤ 1 / 3 + w i / (3 * m)
    rw [show 1 / 3 + w i / (3 * m) = (m + w i) / (3 * m) by field_simp]
    exact div_nonneg (by linarith) (by positivity)
  have hxs : x 0 + x 1 + x 2 = 1 := by
    simp only [x, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  have hxz : ∃ i, x i = 0 := by
    have key : ∃ i, -w i = m := by
      rcases max_choice (-w 0) (max (-w 1) (-w 2)) with h | h
      · exact ⟨0, h.symm⟩
      · rcases max_choice (-w 1) (-w 2) with h' | h'
        · exact ⟨1, (h.trans h').symm⟩
        · exact ⟨2, (h.trans h').symm⟩
    obtain ⟨i, hi⟩ := key
    refine ⟨i, ?_⟩
    show 1 / 3 + w i / (3 * m) = 0
    rw [show w i = -m by linarith]
    field_simp
    ring
  obtain ⟨i, hi⟩ := hxz
  refine ⟨ptOfCoords x hx0 hxs i hi, Subtype.ext ?_⟩
  have hpl : planeMap x = (1 / (3 * m)) • z.1 := by
    ext k
    fin_cases k
    · show x 0 - x 1 = 1 / (3 * m) * z0
      simp only [x, w, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring
    · show x 0 + x 1 - 2 * x 2 = 1 / (3 * m) * z1
      simp only [x, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      field_simp
      ring
  show ‖planeMap (coordMap circleComplex _)‖⁻¹ • planeMap (coordMap circleComplex _) = z.1
  rw [coordMap_ptOfCoords, hpl, norm_smul, norm_eq_of_mem_sphere z, mul_one, smul_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (by positivity), one_smul]

instance : CompactSpace circleComplex.realization :=
  inferInstanceAs (CompactSpace (Quot circleComplex.FaceRel))

/-- `|∂Δ²| ≃ₜ S¹`. -/
noncomputable def circleHomeomorph : circleComplex.realization ≃ₜ CircleR2 :=
  continuous_circleFun.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective circleFun ⟨circleFun_injective, circleFun_surjective⟩)

/-- The boundary `∂Δ²` of the triangle triangulates the unit circle `S¹ ⊆ ℝ²`. -/
noncomputable def circleTriangulation : Triangulation CircleR2 :=
  ⟨Fin 3, circleComplex, circleHomeomorph⟩

/-- The vertex `i` of the triangulated circle, a point of `S¹`. -/
noncomputable def circleVertex (i : Fin 3) : CircleR2 := circleHomeomorph (vtx circleComplex i)

theorem circleVertex_zero_ne_one : circleVertex 0 ≠ circleVertex 1 := by
  intro h
  have := congrFun (congrArg (coordMap circleComplex) (circleHomeomorph.injective h)) 0
  rw [coordMap_vtx, coordMap_vtx] at this
  simp at this

/-- A vertex of the triangulated circle is a finite subcomplex of `S¹`. -/
theorem isFiniteSubcomplex_circleVertex (i : Fin 3) :
    ({circleVertex i} : Set CircleR2).IsFiniteSubcomplex :=
  ⟨circleTriangulation, {⟨{i}, circleComplex.singleton_mem i⟩}, Set.finite_singleton _, by
    exact ((congrArg (Set.image circleHomeomorph) (image_singleton_face circleComplex i)).trans
      Set.image_singleton).symm⟩

/-- Stereographic projection from `v` deformation retracts `S¹ − {v}` onto a point `w ≠ v`. -/
noncomputable def pointHomotopy (v w : CircleR2) (hw : w ∈ ({v} : Set CircleR2)ᶜ) :
    (ContinuousMap.id ↥({v} : Set CircleR2)ᶜ).HomotopyRel
      (((ContinuousMap.id ↥({v} : Set CircleR2)ᶜ).restrict
        (Subtype.val ⁻¹' ({w} : Set CircleR2))).comp
        (ContinuousMap.const _ ⟨⟨w, hw⟩, rfl⟩))
      (Subtype.val ⁻¹' ({w} : Set CircleR2)) :=
  let s := stereographic (norm_eq_of_mem_sphere v)
  have hsrc : ∀ x : ↥({v} : Set CircleR2)ᶜ, x.1 ∈ s.source := fun x => x.2
  have hinv : ∀ x : ↥({v} : Set CircleR2)ᶜ, s.symm (s x.1) = x.1 := fun x => s.left_inv (hsrc x)
  { toFun := fun p => ⟨s.symm ((1 - (p.1 : ℝ)) • s p.2.1 + (p.1 : ℝ) • s w),
      s.map_target (by simp [s])⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      refine s.continuousOn_symm.comp_continuous ?_ fun _ => by simp [s]
      have hs : Continuous fun x : ↥({v} : Set CircleR2)ᶜ => s x.1 :=
        s.continuousOn.comp_continuous continuous_subtype_val hsrc
      have ht : Continuous fun p : unitInterval × ↥({v} : Set CircleR2)ᶜ => (p.1 : ℝ) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub ht).smul (hs.comp continuous_snd)).add
        (ht.smul continuous_const)
    map_zero_left := fun x => Subtype.ext (by simp [hinv x])
    map_one_left := fun x => Subtype.ext (by simp [hinv ⟨w, hw⟩])
    prop' := fun t x hx => Subtype.ext (by
      have hx : x.1 = w := hx
      simp only [ContinuousMap.coe_mk, ContinuousMap.id_apply]
      rw [hx, ← add_smul, sub_add_cancel, one_smul, ← hx, hinv x]) }

/-- The geometric Spanier–Whitehead dual `D₀X ⊆ S¹` of the vertex `X = {0}` of the triangulated
circle: the vertex `{1}`, onto which `S¹ − X ≅ ℝ` deformation retracts (stereographic projection
from `X`). Both `X` and `D₀X` are finite subcomplexes (`isFiniteSubcomplex_circleVertex`). -/
noncomputable def pointDual : GeometricSpanierWhiteheadDual 0 {circleVertex 0} where
  carrier := {circleVertex 1}
  isFiniteSubcomplex := isFiniteSubcomplex_circleVertex 1
  subset_compl := Set.singleton_subset_iff.2 circleVertex_zero_ne_one.symm
  retraction := ContinuousMap.const _ ⟨⟨circleVertex 1, circleVertex_zero_ne_one.symm⟩, rfl⟩
  homotopy := pointHomotopy _ _ circleVertex_zero_ne_one.symm

end GeometricSpanierWhiteheadDual

namespace AbstractSimplicialComplex

open DefectTQFT GeometricSpanierWhiteheadDual
  Published2.SimplicialNeighbourhood

/-- The edge `{0, 1}` of `∂Δ²` with its vertices. -/
def edge01 : PreAbstractSimplicialComplex (Fin 3) where
  faces := {s | s.Nonempty ∧ s ⊆ {0, 1}}
  isRelLowerSet_faces := fun _ ⟨hs, h⟩ => ⟨hs, fun _ hts hne => ⟨hne, le_trans hts h⟩⟩

/-- In the circle of three edges the simplices that meet one of the edges make up the whole circle,
but the regular neighbourhood of the edge does not contain the opposite vertex.
Catalogue: ht-con-regular-neighborhood. -/
theorem opposite_notMem_regularNeighborhood_edge01 :
    neighbourhood circleComplex.toPreAbstractSimplicialComplex edge01 =
      circleComplex.toPreAbstractSimplicialComplex ∧
    ({{{2}}} : Finset (Finset (Finset (Fin 3)))) ∉
      (circleComplex.regularNeighborhood edge01).faces := by
  constructor
  · refine le_antisymm ?_ fun s hs => ⟨hs.1, ?_⟩
    · rintro s ⟨hs, t, ht, hst, -⟩
      exact (circleComplex.isRelLowerSet_faces ht).2 hst hs
    · have h : ∀ s : Finset (Fin 3), s.Nonempty → s ≠ Finset.univ → ∃ t : Finset (Fin 3),
          (t.Nonempty ∧ t ≠ Finset.univ) ∧ s ⊆ t ∧ ∃ v ∈ t, v = 0 ∨ v = 1 := by decide
      obtain ⟨t, ht, hst, v, hv, hv'⟩ := h s hs.1 hs.2
      exact ⟨t, ht, hst, v, hv, Finset.singleton_nonempty v, by simpa using hv'⟩
  · rintro ⟨-, c, hc, hsub, d, hd, hd0⟩
    have h2 := singleton_mem_subdivision.1 hd0
    obtain ⟨s, hs⟩ := h2.1
    rcases hc.2.2.total (hsub (Finset.mem_singleton_self _)) hd with h | h
    · have := (h2.2.1 _ (h (Finset.mem_singleton_self _))).2
      revert this
      decide
    · have h5 := (h2.2.1 s hs).2
      rw [Finset.mem_singleton.1 (h hs)] at h5
      revert h5
      decide

end AbstractSimplicialComplex

namespace SequentialPrespectrum

open Topology.Homotopy unitInterval

section BoolPoint

end BoolPoint

section SierpinskiPoint

open Classical in
/-- A (discontinuous) separating function on `T₀ × I`: `(p, r) ↦ [¬p] r²(1 - r)`. -/
noncomputable def sierPointSep (q : Prop × I) : ℝ :=
  (if q.1 then 0 else 1) * ((q.2 : ℝ) ^ 2 * (1 - q.2))

theorem sierPointSep_collapsed (q : Prop × I) (h : PointedTopCat.SuspensionCollapsed True q) :
    sierPointSep q = 0 := by
  rcases h with h | h | h
  · simp [sierPointSep, h]
  · simp [sierPointSep, h]
  · simp [sierPointSep, h]

end SierpinskiPoint

end SequentialPrespectrum

end

end
