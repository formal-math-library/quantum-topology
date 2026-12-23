import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.CellPoints
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.Lattice

/-!
# Skeleta of a realisation and radial pushes

The points of a realisation whose cells have dimension at most `d` form a closed set, and a path
stays in one of them.  Away from the copies of a chosen interior point `c` of the `d`-simplex in
the cells of dimension `d`, this set is pushed radially onto the cells of smaller dimension, by a
homotopy that moves every point along a straight line of its cell.

## Main definitions

* `CobordismGeneral.skeletonSet X d`, `CobordismGeneral.centres X c`.
* `CobordismGeneral.radialPush c p t`: the point at time `t` of the push away from `c`.

## Main results

* `CobordismGeneral.exists_forall_mem_skeletonSet`: a path stays in a skeleton.
* `CobordismGeneral.continuous_radialPush`: the push is continuous away from the centres.
-/

universe u

open CategoryTheory Simplicial Opposite SSet Topology

namespace CobordismGeneral

variable {X : SSet.{u}} {n m : SimplexCategory} {d : ℕ}

/-- The point of a face is the point of the simplex at its image. -/
theorem toTopSimplexMap_face (x : X.obj (op m)) (f : n ⟶ m) (w : Simp n) :
    toTopSimplexMap x (stdSimplex.map f.toOrderHom w) = toTopSimplexMap (X.map f.op x) w :=
  (toTopSimplexMap_map f x w).symm

/-- A nondegenerate simplex reads its interior points as themselves. -/
theorem cellAt_interior (y : X.nonDegenerate d) {u : Simp ⦋d⦌} (hu : IsInterior u) :
    cellAt (toTopSimplexMap y.1 u) = ⟨d, y, u, hu⟩ :=
  cellAt_toTopSimplexMap ⟨d, 𝟙 _, 𝟙 _, u, inferInstance, hu, stdSimplex.map_id_apply u,
    stdSimplex.map_id_apply u, rfl⟩

/-- The cell of a point of a simplex is no larger than the simplex. -/
theorem dim_cellAt_le (x : X.obj (op n)) (z : Simp n) :
    (cellAt (toTopSimplexMap x z)).dim ≤ n.len := by
  obtain ⟨c, hc⟩ := exists_reads x z
  rw [cellAt_toTopSimplexMap hc]
  obtain ⟨k, δ, σ, w, hδ, hw, -, hσw, -⟩ := hc
  have : Epi σ := hw.map_iff.1 (hσw.symm ▸ c.interior)
  exact (SimplexCategory.len_le_of_epi σ).trans (SimplexCategory.len_le_of_mono δ)

/-- The cell of a boundary point of a simplex is smaller than the simplex. -/
theorem dim_cellAt_lt (x : X _⦋d⦌) {z : Simp ⦋d⦌} (hz : ¬IsInterior z) :
    (cellAt (toTopSimplexMap x z)).dim < d := by
  obtain ⟨k, δ, w, hδ, hw, rfl⟩ := exists_mono_interior z
  rw [toTopSimplexMap_face]
  refine (dim_cellAt_le _ w).trans_lt (lt_of_le_of_ne (SimplexCategory.len_le_of_mono δ) ?_)
  exact fun h => hz (hw.map_iff.2
    (have := (SimplexCategory.isIso_iff_of_mono δ).2 h; inferInstance))

variable (X) in
/-- The points of a realisation whose cells have dimension at most `d`. -/
def skeletonSet (d : ℕ) : Set (SSet.toTop.obj X) :=
  {p | (cellAt p).dim ≤ d}

/-- A face of a simplex lies in a skeleton when it comes from a simplex of that dimension. -/
def IsSmallFace (x : X.obj (op n)) (d : ℕ) {k : ℕ} (δ : ⦋k⦌ ⟶ n) : Prop :=
  ∃ (e : ℕ) (σ : ⦋k⦌ ⟶ ⦋e⦌) (y : X.nonDegenerate e), e ≤ d ∧ X.map δ.op x = X.map σ.op y.1

/-- The faces of a simplex, a finite type. -/
abbrev FaceIndex (n : SimplexCategory) : Type :=
  Σ k : Fin (n.len + 1), ⦋(k : ℕ)⦌ ⟶ n

/-- The points of a simplex that lie in a skeleton are those of its small faces. -/
theorem mem_skeletonSet_iff (x : X.obj (op n)) (z : Simp n) :
    toTopSimplexMap x z ∈ skeletonSet X d ↔
      ∃ f : FaceIndex n, Mono f.2 ∧ IsSmallFace x d f.2 ∧
        z ∈ Set.range (stdSimplex.map f.2.toOrderHom) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_reads x z
    rw [skeletonSet, Set.mem_ofPred_eq, cellAt_toTopSimplexMap hc] at h
    obtain ⟨k, δ, σ, w, hδ, -, hz, -, he⟩ := hc
    exact ⟨⟨⟨k, Nat.lt_succ_of_le (SimplexCategory.len_le_of_mono δ)⟩, δ⟩, hδ,
      ⟨c.dim, σ, c.simplex, h, he⟩, w, hz⟩
  · rintro ⟨f, -, ⟨e, σ, y, hy, he⟩, w, rfl⟩
    rw [skeletonSet, Set.mem_ofPred_eq, toTopSimplexMap_face, he, ← toTopSimplexMap_face]
    exact (dim_cellAt_le _ _).trans hy

/-- The skeleta of a realisation are closed. -/
theorem isClosed_skeletonSet (d : ℕ) : IsClosed (skeletonSet X d) := by
  rw [isClosed_realisation_iff]
  intro n x
  have h : toTopSimplexMap x ⁻¹' skeletonSet X d = ⋃ f : {f : FaceIndex n // Mono f.2 ∧
      IsSmallFace x d f.2}, Set.range (stdSimplex.map f.1.2.toOrderHom) := by
    ext z
    simp only [Set.mem_preimage, mem_skeletonSet_iff, Set.mem_iUnion]
    exact ⟨fun ⟨f, h₁, h₂, h₃⟩ => ⟨⟨f, h₁, h₂⟩, h₃⟩, fun ⟨f, h⟩ => ⟨f.1, f.2.1, f.2.2, h⟩⟩
  rw [h]
  exact isClosed_iUnion_of_finite fun f =>
    (isCompact_range (stdSimplex.continuous_map _)).isClosed

/-- The images of one interior point in a set of nondegenerate simplices form a closed set. -/
theorem isClosed_image_interior {u : Simp ⦋d⦌} (hu : IsInterior u)
    (T : Set (X.nonDegenerate d)) :
    IsClosed {p | ∃ y ∈ T, toTopSimplexMap y.1 u = p} := by
  rw [isClosed_realisation_iff]
  intro n x
  let P : (Σ f : FaceIndex n, ⦋(f.1 : ℕ)⦌ ⟶ ⦋d⦌) → Prop := fun f =>
    ∃ y ∈ T, X.map f.1.2.op x = X.map f.2.op y.1
  have h : toTopSimplexMap x ⁻¹' {p | ∃ y ∈ T, toTopSimplexMap y.1 u = p} =
      ⋃ f : Subtype P, stdSimplex.map f.1.1.2.toOrderHom ''
        {w | stdSimplex.map f.1.2.toOrderHom w = u} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨y, hy, hp⟩
      obtain ⟨c, hc⟩ := exists_reads x z
      have e := (cellAt_toTopSimplexMap hc).symm.trans
        ((congrArg cellAt hp.symm).trans (cellAt_interior y hu))
      subst e
      obtain ⟨k, δ, σ, w, hδ, -, hz, hσ, he⟩ := hc
      exact ⟨⟨⟨⟨⟨k, Nat.lt_succ_of_le (SimplexCategory.len_le_of_mono δ)⟩, δ⟩, σ⟩, y, hy, he⟩,
        w, hσ, hz⟩
    · rintro ⟨⟨⟨⟨k, δ⟩, σ⟩, y, hy, he⟩, w, hw, rfl⟩
      refine ⟨y, hy, ?_⟩
      dsimp only at hw he ⊢
      rw [← hw, toTopSimplexMap_face, toTopSimplexMap_face, he]
  rw [h]
  exact isClosed_iUnion_of_finite fun f =>
    ((isClosed_eq (stdSimplex.continuous_map _) continuous_const).isCompact.image
      (stdSimplex.continuous_map _)).isClosed

/-- The points of a realisation are closed. -/
theorem isClosed_point (p : SSet.toTop.obj X) : IsClosed {p} := by
  convert isClosed_image_interior (cellAt p).interior {(cellAt p).simplex}
  ext q
  simp [toTopSimplexMap_cellAt, eq_comm]

/-- A set with finitely many points in each skeleton is closed. -/
theorem isClosed_of_forall_finite (S : Set (SSet.toTop.obj X))
    (h : ∀ d, (S ∩ skeletonSet X d).Finite) : IsClosed S := by
  rw [isClosed_realisation_iff]
  intro n x
  have : toTopSimplexMap x ⁻¹' S = toTopSimplexMap x ⁻¹' (S ∩ skeletonSet X n.len) := by
    ext z
    simp [skeletonSet, dim_cellAt_le x z]
  rw [this, ← Set.biUnion_of_singleton (S ∩ skeletonSet X n.len)]
  exact ((h n.len).isClosed_biUnion fun p _ => isClosed_point p).preimage
    (toTopSimplexMap x).continuous

/-- A path stays in a skeleton. -/
theorem exists_forall_mem_skeletonSet (γ : C(unitInterval, SSet.toTop.obj X)) :
    ∃ d, ∀ t, γ t ∈ skeletonSet X d := by
  by_contra hc
  push Not at hc
  choose t ht using hc
  let S := Set.range fun j => γ (t j)
  have hS : ∀ T ⊆ S, IsClosed T := fun T hT => isClosed_of_forall_finite T fun d => by
    refine Set.Finite.subset ((Set.finite_lt_nat d).image fun j => γ (t j)) ?_
    rintro p ⟨hp, hd⟩
    obtain ⟨j, rfl⟩ := hT hp
    have h1 : j < (cellAt (γ (t j))).dim := by simpa [skeletonSet] using ht j
    exact ⟨j, h1.trans_le hd, rfl⟩
  have hK : IsCompact S := (isCompact_range γ.continuous).of_isClosed_subset (hS S subset_rfl) (by
    rintro _ ⟨j, rfl⟩
    exact ⟨t j, rfl⟩)
  have hfin : S.Finite := hK.finite (isDiscrete_iff_forall_subset_exists_isOpen.2 fun T hT =>
    ⟨(S \ T)ᶜ, (hS _ Set.sdiff_subset).isOpen_compl, by
      rw [Set.compl_sdiff, Set.union_inter_distrib_right, Set.compl_inter_self, Set.union_empty,
        Set.inter_eq_left.2 hT]⟩)
  obtain ⟨D, hD⟩ := (hfin.image fun p => (cellAt p).dim).bddAbove
  exact ht D (hD ⟨_, ⟨D, rfl⟩, rfl⟩)

/-- A map on a locally closed part of a realisation is continuous when it is so on the simplices. -/
theorem continuous_of_forall_simplex {T : Type*} [TopologicalSpace T] {F O : Set (SSet.toTop.obj X)}
    (hF : IsClosed F) (hO : IsOpen O) (K : ↥(F ∩ O) → T)
    (h : ∀ n (x : X.obj (op n)),
      Continuous fun z : ↥(toTopSimplexMap x ⁻¹' (F ∩ O)) => K ⟨toTopSimplexMap x z, z.2⟩) :
    Continuous K := by
  refine continuous_def.2 fun U hU => isOpen_induced_iff.2
    ⟨{p | p ∈ O ∧ ∀ hp : p ∈ F ∩ O, K ⟨p, hp⟩ ∈ U},
      Monodromy.isOpen_of_forall_preimage _ fun n x => ?_, ?_⟩
  · obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1 ((h n x).isOpen_preimage U hU)
    have : toTopSimplexMap x ⁻¹' {p | p ∈ O ∧ ∀ hp : p ∈ F ∩ O, K ⟨p, hp⟩ ∈ U} =
        toTopSimplexMap x ⁻¹' O ∩ (V ∪ (toTopSimplexMap x ⁻¹' F)ᶜ) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union,
        Set.mem_compl_iff]
      refine and_congr_right fun hz => ?_
      by_cases hF' : toTopSimplexMap x z ∈ F
      · have e := Set.ext_iff.1 hVeq ⟨z, hF', hz⟩
        simp only [Set.mem_preimage] at e
        exact ⟨fun hp => Or.inl (e.2 (hp ⟨hF', hz⟩)),
          fun hp _ => e.1 (hp.resolve_right fun h => h hF')⟩
      · exact ⟨fun _ => Or.inr hF', fun _ hp => absurd hp.1 hF'⟩
    rw [this]
    exact (hO.preimage (toTopSimplexMap x).continuous).inter
      (hV.union (hF.preimage (toTopSimplexMap x).continuous).isOpen_compl)
  · ext ⟨p, hp⟩
    exact ⟨fun h => h.2 hp, fun h => ⟨hp.2, fun _ => h⟩⟩

/-- The share of the way from an interior point `c` of a simplex to the boundary at which a point
lies, on the ray from `c` through it. -/
noncomputable def radialRatio (c u : Simp ⦋d⦌) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin (d + 1) => (c i - u i) / c i

/-- The ratio is positive away from the centre. -/
theorem radialRatio_pos {c u : Simp ⦋d⦌} (hc : IsInterior c) (h : u ≠ c) :
    0 < radialRatio c u := by
  obtain ⟨i, hi⟩ : ∃ i, u i < c i := by
    by_contra hh
    push Not at hh
    exact h (stdSimplex.ext (funext fun i => ((Finset.sum_eq_sum_iff_of_le fun j _ => hh j).1
      ((stdSimplex.sum_eq_one c).trans (stdSimplex.sum_eq_one u).symm) i (Finset.mem_univ i)).symm))
  exact lt_of_lt_of_le (div_pos (sub_pos.2 hi) (hc i))
    (Finset.le_sup' (fun i => (c i - u i) / c i) (Finset.mem_univ i))

/-- A coordinate is bounded by the ratio. -/
theorem sub_le_mul_radialRatio {c : Simp ⦋d⦌} (hc : IsInterior c) (u : Simp ⦋d⦌)
    (i : Fin (d + 1)) : c i - u i ≤ c i * radialRatio c u :=
  (div_le_iff₀' (hc i)).1 (Finset.le_sup' (fun i => (c i - u i) / c i) (Finset.mem_univ i))

/-- The ratio is at most one. -/
theorem radialRatio_le_one {c : Simp ⦋d⦌} (hc : IsInterior c) (u : Simp ⦋d⦌) :
    radialRatio c u ≤ 1 :=
  Finset.sup'_le _ _ fun i _ => (div_le_one (hc i)).2 (by linarith [stdSimplex.zero_le u i])

/-- The factor by which the push at time `t` stretches the distance from the centre. -/
noncomputable def radialFactor (c u : Simp ⦋d⦌) (t : unitInterval) : ℝ :=
  1 - (t : ℝ) + (t : ℝ) / radialRatio c u

/-- The stretched coordinates are nonnegative. -/
theorem radial_nonneg {c : Simp ⦋d⦌} (hc : IsInterior c) {u : Simp ⦋d⦌} (h : u ≠ c)
    (t : unitInterval) (i : Fin (d + 1)) :
    0 ≤ c i + (u i - c i) * radialFactor c u t := by
  have hM := radialRatio_pos hc h
  have h2 : 0 ≤ c i + (u i - c i) / radialRatio c u := by
    rw [add_div' _ _ _ hM.ne']
    exact div_nonneg (by linarith [sub_le_mul_radialRatio hc u i]) hM.le
  have h3 : c i + (u i - c i) * radialFactor c u t =
      (1 - (t : ℝ)) * u i + (t : ℝ) * (c i + (u i - c i) / radialRatio c u) := by
    rw [radialFactor]; ring
  rw [h3]
  exact add_nonneg (mul_nonneg (sub_nonneg.2 (unitInterval.le_one t)) (stdSimplex.zero_le u i))
    (mul_nonneg (unitInterval.nonneg t) h2)

/-- The straight push of a point other than the centre towards the boundary. -/
noncomputable def radial {c : Simp ⦋d⦌} (hc : IsInterior c)
    (q : {u : Simp ⦋d⦌ // u ≠ c} × unitInterval) : Simp ⦋d⦌ :=
  ⟨fun i => c i + (q.1.1 i - c i) * radialFactor c q.1.1 q.2,
    fun i => radial_nonneg hc q.1.2 q.2 i, by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, stdSimplex.sum_eq_one,
        stdSimplex.sum_eq_one, sub_self, zero_mul, add_zero]⟩

/-- The straight push is continuous. -/
theorem continuous_radial {c : Simp ⦋d⦌} (hc : IsInterior c) : Continuous (radial hc) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have hu : ∀ j, Continuous fun q : {u : Simp ⦋d⦌ // u ≠ c} × unitInterval => q.1.1 j := fun j =>
    (continuous_apply j).comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst))
  have hM : Continuous fun q : {u : Simp ⦋d⦌ // u ≠ c} × unitInterval => radialRatio c q.1.1 :=
    continuous_iff_continuousAt.2 fun q => Filter.Tendsto.finset_sup'_nhds_apply _ fun j _ =>
      ((continuous_const.sub (hu j)).div_const _).continuousAt
  have hs : Continuous fun q : {u : Simp ⦋d⦌ // u ≠ c} × unitInterval => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  exact continuous_const.add (((hu i).sub continuous_const).mul
    ((continuous_const.sub hs).add (hs.div hM fun q => (radialRatio_pos hc q.1.2).ne')))

/-- The push starts at the point. -/
theorem radial_zero {c : Simp ⦋d⦌} (hc : IsInterior c) (u : {u : Simp ⦋d⦌ // u ≠ c}) :
    radial hc (u, 0) = u := by
  refine stdSimplex.ext (funext fun i => ?_)
  show c i + (u.1 i - c i) * radialFactor c u.1 0 = u.1 i
  simp [radialFactor]

/-- The push ends on the boundary. -/
theorem not_isInterior_radial_one {c : Simp ⦋d⦌} (hc : IsInterior c)
    (u : {u : Simp ⦋d⦌ // u ≠ c}) : ¬IsInterior (radial hc (u, 1)) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun i : Fin (d + 1) => (c i - u.1 i) / c i
  intro h
  have h' : 0 < c i + (u.1 i - c i) * radialFactor c u.1 1 := h i
  have e : radialRatio c u.1 * c i = c i - u.1 i := by
    rw [radialRatio, hi, div_mul_cancel₀ _ (hc i).ne']
  have hM := radialRatio_pos hc u.2
  rw [radialFactor, Set.Icc.coe_one, sub_self, zero_add, mul_one_div, add_div' _ _ _ hM.ne',
    lt_div_iff₀ hM] at h'
  linarith

/-- The push fixes the boundary. -/
theorem radial_of_not_isInterior {c : Simp ⦋d⦌} (hc : IsInterior c)
    (u : {u : Simp ⦋d⦌ // u ≠ c}) (hu : ¬IsInterior u.1) (t : unitInterval) :
    radial hc (u, t) = u := by
  simp only [IsInterior, not_forall, not_lt] at hu
  obtain ⟨i, hi⟩ := hu
  have h1 : radialRatio c u.1 = 1 := le_antisymm (radialRatio_le_one hc u.1) (by
    have h := Finset.le_sup' (fun i => (c i - u.1 i) / c i) (Finset.mem_univ i)
    rw [le_antisymm hi (stdSimplex.zero_le u.1 i), sub_zero, div_self (hc i).ne'] at h
    exact h)
  refine stdSimplex.ext (funext fun j => ?_)
  show c j + (u.1 j - c j) * radialFactor c u.1 t = u.1 j
  rw [radialFactor, h1, div_one, sub_add_cancel, mul_one, add_sub_cancel]

variable (X) in
/-- The images of a point `c` of the `d`-simplex in the nondegenerate simplices. -/
def centres (c : Simp ⦋d⦌) : Set (SSet.toTop.obj X) :=
  {p | ∃ y : X.nonDegenerate d, toTopSimplexMap y.1 c = p}

/-- The centres form a closed set. -/
theorem isClosed_centres {c : Simp ⦋d⦌} (hc : IsInterior c) : IsClosed (centres X c) := by
  simpa [centres] using isClosed_image_interior hc (Set.univ : Set (X.nonDegenerate d))

open Classical in
/-- The push away from the centres: a point in a cell of dimension `d` moves along the ray from
the centre, the other points stay. -/
noncomputable def radialPush {c : Simp ⦋d⦌} (hc : IsInterior c) (p : SSet.toTop.obj X)
    (t : unitInterval) : SSet.toTop.obj X :=
  if h : ∃ (y : X.nonDegenerate d) (u : {u : Simp ⦋d⦌ // u ≠ c}),
      IsInterior u.1 ∧ toTopSimplexMap y.1 u.1 = p then
    toTopSimplexMap h.choose.1 (radial hc (h.choose_spec.choose, t))
  else p

/-- Interior points of nondegenerate simplices with one image are pushed alike. -/
theorem toTopSimplexMap_radial_congr {c : Simp ⦋d⦌} (hc : IsInterior c) {y y' : X.nonDegenerate d}
    {u u' : {u : Simp ⦋d⦌ // u ≠ c}} (hu : IsInterior u.1) (hu' : IsInterior u'.1)
    (h : toTopSimplexMap y.1 u.1 = toTopSimplexMap y'.1 u'.1) (t : unitInterval) :
    toTopSimplexMap y.1 (radial hc (u, t)) = toTopSimplexMap y'.1 (radial hc (u', t)) := by
  have e := (cellAt_interior y hu).symm.trans ((congrArg cellAt h).trans (cellAt_interior y' hu'))
  simp only [RealisationCell.mk.injEq, heq_eq_eq, true_and] at e
  obtain rfl := e.1
  obtain rfl := Subtype.ext e.2
  rfl

/-- The push on a nondegenerate simplex of dimension `d`. -/
theorem radialPush_toTopSimplexMap {c : Simp ⦋d⦌} (hc : IsInterior c) (y : X.nonDegenerate d)
    (u : {u : Simp ⦋d⦌ // u ≠ c}) (t : unitInterval) :
    radialPush hc (toTopSimplexMap y.1 u.1) t = toTopSimplexMap y.1 (radial hc (u, t)) := by
  unfold radialPush
  split_ifs with h
  · obtain ⟨hi, he⟩ := h.choose_spec.choose_spec
    have h1 := (cellAt_interior h.choose hi).symm.trans (congrArg cellAt he)
    by_cases hu : IsInterior u.1
    · exact toTopSimplexMap_radial_congr hc hi hu he t
    · have h2 := dim_cellAt_lt y.1 hu
      rw [← h1] at h2
      exact absurd h2 (lt_irrefl d)
  · rw [radial_of_not_isInterior hc u fun hu => h ⟨y, u, hu, rfl⟩]

/-- The push fixes the cells of other dimensions. -/
theorem radialPush_of_ne {c : Simp ⦋d⦌} (hc : IsInterior c) {p : SSet.toTop.obj X}
    (hp : (cellAt p).dim ≠ d) (t : unitInterval) : radialPush hc p t = p := by
  refine dif_neg ?_
  rintro ⟨y, u, hu, rfl⟩
  exact hp (congrArg RealisationCell.dim (cellAt_interior y hu))

/-- A point that is not a centre is pushed along its cell. -/
theorem exists_radialPush_eq {c : Simp ⦋d⦌} (hc : IsInterior c) {p : SSet.toTop.obj X}
    (hd : (cellAt p).dim = d) (hp : p ∉ centres X c) :
    ∃ (y : X.nonDegenerate d) (u : {u : Simp ⦋d⦌ // u ≠ c}), toTopSimplexMap y.1 u.1 = p ∧
      ∀ t, radialPush hc p t = toTopSimplexMap y.1 (radial hc (u, t)) := by
  subst hd
  exact ⟨(cellAt p).simplex, ⟨(cellAt p).coord, fun e => hp ⟨(cellAt p).simplex,
    e ▸ toTopSimplexMap_cellAt p⟩⟩, toTopSimplexMap_cellAt p, fun t => by
      refine (congrArg (radialPush hc · t) (toTopSimplexMap_cellAt p)).symm.trans ?_
      exact radialPush_toTopSimplexMap hc _ ⟨(cellAt p).coord, _⟩ t⟩

/-- A left inverse of a monomorphism of the simplex category. -/
def retraction {k : ℕ} (δ : ⦋k⦌ ⟶ n) : n ⟶ ⦋k⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun j => (insert 0 (Finset.univ.filter fun i => δ.toOrderHom i ≤ j)).max'
        (Finset.insert_nonempty _ _)
      monotone' := fun _ _ hab => Finset.max'_subset _ (Finset.insert_subset_insert _
        fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ i,
          (Finset.mem_filter.1 hi).2.trans hab⟩) }

/-- The retraction undoes a monomorphism on vertices. -/
theorem retraction_apply {k : ℕ} (δ : ⦋k⦌ ⟶ n) [Mono δ] (i : Fin (k + 1)) :
    (retraction δ).toOrderHom (δ.toOrderHom i) = i := by
  have hi : Function.Injective δ.toOrderHom := SimplexCategory.mono_iff_injective.1 inferInstance
  have hs : StrictMono δ.toOrderHom := δ.toOrderHom.monotone.strictMono_of_injective hi
  refine le_antisymm (Finset.max'_le _ (Finset.insert_nonempty _ _) _ fun j hj => ?_) ?_
  · rcases Finset.mem_insert.1 hj with rfl | hj
    · exact Fin.zero_le _
    · exact hs.le_iff_le.1 (Finset.mem_filter.1 hj).2
  · refine Finset.le_max' _ i (Finset.mem_insert_of_mem ?_)
    simp

/-- The retraction undoes a monomorphism. -/
theorem map_retraction {k : ℕ} (δ : ⦋k⦌ ⟶ n) [Mono δ] (w : Simp ⦋k⦌) :
    stdSimplex.map (retraction δ).toOrderHom (stdSimplex.map δ.toOrderHom w) = w :=
  (stdSimplex.map_comp_apply _ _ w).trans
    ((congrArg (fun f : Fin (k + 1) → Fin (k + 1) => stdSimplex.map f w)
      (funext (retraction_apply δ))).trans (stdSimplex.map_id_apply w))

/-- On a small face of a simplex the push is continuous. -/
theorem continuousOn_radialPush_face {c : Simp ⦋d⦌} (hc : IsInterior c) (x : X.obj (op n))
    {k e : ℕ} (δ : ⦋k⦌ ⟶ n) [Mono δ] (σ : ⦋k⦌ ⟶ ⦋e⦌) (y : X.nonDegenerate e) (he : e ≤ d)
    (hy : X.map δ.op x = X.map σ.op y.1) :
    ContinuousOn (fun q : Simp n × unitInterval => radialPush hc (toTopSimplexMap x q.1) q.2)
      ((Set.range (stdSimplex.map δ.toOrderHom) ∩
        toTopSimplexMap x ⁻¹' (centres X c)ᶜ) ×ˢ Set.univ) := by
  let g : Simp n → Simp ⦋e⦌ := fun z =>
    stdSimplex.map σ.toOrderHom (stdSimplex.map (retraction δ).toOrderHom z)
  have hgc : Continuous g :=
    (stdSimplex.continuous_map _).comp (stdSimplex.continuous_map _)
  have hg : ∀ z ∈ Set.range (stdSimplex.map δ.toOrderHom),
      toTopSimplexMap x z = toTopSimplexMap y.1 (g z) := by
    rintro z ⟨w, rfl⟩
    simp only [g, map_retraction]
    rw [toTopSimplexMap_face, toTopSimplexMap_face, hy]
  rcases he.lt_or_eq with he | rfl
  · refine ContinuousOn.congr ((toTopSimplexMap x).continuous.comp continuous_fst).continuousOn
      fun q hq => radialPush_of_ne hc ?_ q.2
    rw [hg q.1 hq.1.1]
    exact ((dim_cellAt_le y.1 _).trans_lt he).ne
  · rw [continuousOn_iff_continuous_domRestrict]
    let A : Set (Simp n × unitInterval) := (Set.range (stdSimplex.map δ.toOrderHom) ∩
      toTopSimplexMap x ⁻¹' (centres X c)ᶜ) ×ˢ Set.univ
    have hne : ∀ q : A, g q.1.1 ≠ c := fun q h =>
      q.2.1.2 ⟨y, (congrArg (toTopSimplexMap y.1) h.symm).trans (hg _ q.2.1.1).symm⟩
    have hpt : Continuous fun q : A => (⟨g q.1.1, hne q⟩ : {u : Simp ⦋e⦌ // u ≠ c}) :=
      (hgc.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _
    refine Continuous.congr ((toTopSimplexMap y.1).continuous.comp ((continuous_radial hc).comp
      (hpt.prodMk (continuous_snd.comp continuous_subtype_val)))) fun q => ?_
    change _ = radialPush hc (toTopSimplexMap x q.1.1) q.1.2
    rw [hg q.1.1 q.2.1.1]
    exact (radialPush_toTopSimplexMap hc y ⟨g q.1.1, hne q⟩ q.1.2).symm

/-- The push is continuous away from the centres in the skeleton of dimension `d`. -/
theorem continuous_radialPush {c : Simp ⦋d⦌} (hc : IsInterior c) :
    Continuous fun q : ↥(skeletonSet X d ∩ (centres X c)ᶜ) × unitInterval =>
      radialPush hc (q.1 : SSet.toTop.obj X) q.2 := by
  have hW : ∀ p : ↥(skeletonSet X d ∩ (centres X c)ᶜ),
      Continuous fun t => radialPush hc (p : SSet.toTop.obj X) t := fun p => by
    by_cases hd : (cellAt (p : SSet.toTop.obj X)).dim = d
    · obtain ⟨y, u, -, he⟩ := exists_radialPush_eq hc hd p.2.2
      simp only [he]
      exact (toTopSimplexMap y.1).continuous.comp
        ((continuous_radial hc).comp (continuous_const.prodMk continuous_id))
    · simp only [radialPush_of_ne hc hd]
      exact continuous_const
  let K : ↥(skeletonSet X d ∩ (centres X c)ᶜ) → C(unitInterval, SSet.toTop.obj X) :=
    fun p => ⟨_, hW p⟩
  suffices h : Continuous K from ContinuousMap.continuous_uncurry_of_continuous ⟨K, h⟩
  refine continuous_of_forall_simplex (isClosed_skeletonSet d) (isClosed_centres hc).isOpen_compl
    K fun n x => ContinuousMap.continuous_of_continuous_uncurry _ ?_
  let P : Set (Simp n) := toTopSimplexMap x ⁻¹' (skeletonSet X d ∩ (centres X c)ᶜ)
  let C : {f : FaceIndex n // Mono f.2 ∧ IsSmallFace x d f.2} → Set (↥P × unitInterval) :=
    fun f => (fun q : ↥P × unitInterval => (q.1 : Simp n)) ⁻¹'
      Set.range (stdSimplex.map f.1.2.toOrderHom)
  have hC : ∀ f, IsClosed (C f) := fun f =>
    (isCompact_range (stdSimplex.continuous_map _)).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst)
  have hU : ⋃ f, C f = Set.univ := Set.eq_univ_of_forall fun q => by
    obtain ⟨f, h₁, h₂, h₃⟩ := (mem_skeletonSet_iff x (q.1 : Simp n)).1 q.1.2.1
    exact Set.mem_iUnion.2 ⟨⟨f, h₁, h₂⟩, h₃⟩
  have hF : ∀ f, ContinuousOn
      (fun q : ↥P × unitInterval => radialPush hc (toTopSimplexMap x (q.1 : Simp n)) q.2)
      (C f) := by
    rintro ⟨⟨k, δ⟩, hδ, e, σ, y, he, hy⟩
    have : Mono δ := hδ
    let ι : ↥P × unitInterval → Simp n × unitInterval := fun q => ((q.1 : Simp n), q.2)
    have hι : Continuous ι := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hm : Set.MapsTo ι (C ⟨⟨k, δ⟩, hδ, e, σ, y, he, hy⟩)
        ((Set.range (stdSimplex.map δ.toOrderHom) ∩ toTopSimplexMap x ⁻¹' (centres X c)ᶜ) ×ˢ
          Set.univ) := fun q hq => ⟨⟨hq, q.1.2.2⟩, trivial⟩
    exact ContinuousOn.comp
      (g := fun r : Simp n × unitInterval => radialPush hc (toTopSimplexMap x r.1) r.2) (f := ι)
      (continuousOn_radialPush_face hc x δ σ y he hy) hι.continuousOn hm
  exact (locallyFinite_of_finite C).continuous hU hC hF

end CobordismGeneral
