/-
Charts from vertex links that are spheres or balls.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace
import Canon.Other.Proofs.Manifold.Topological
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic.Widening.CheckContinuity
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Combinatorial manifolds are topological manifolds

The open star of a vertex is the open cone on its link.  The cone on the standard triangle, and on
the boundary of the standard tetrahedron, is a closed half-space and all of space in suitable
piecewise linear coordinates, so a complex with such links is a manifold with boundary.

## Main result

* `Canon.GluingSpines.isTopologicalManifoldWithBoundary_of_links`.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex Canon.Ends
open scoped Manifold Topology

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {v : E}

/-- The link is the part of the closed star that avoids the vertex. -/
theorem space_link_eq_baseSet :
    (K.link {v}).space = baseSet (starComplex K v) v := by
  ext x
  simp only [mem_space_iff, baseSet, mem_iUnion, exists_prop]
  refine exists_congr fun s => and_congr_left fun _ => ?_
  show (s ∈ K.faces ∧ Disjoint {v} s ∧ {v} ∪ s ∈ K.faces) ↔
    ((s ∈ K.faces ∧ insert v s ∈ K.faces) ∧ v ∉ s)
  rw [Finset.disjoint_singleton_left, ← Finset.insert_eq]
  tauto

/-- The points of a standard realisation. -/
theorem mem_space_onFinsupp_iff {ι : Type*} [DecidableEq ι] [Fintype ι]
    (A : PreAbstractSimplicialComplex ι) {x : ι →₀ ℝ} :
    x ∈ (onFinsupp (𝕜 := ℝ) A).space ↔
      ∃ s ∈ A.faces, (∀ i, 0 ≤ x i) ∧ (∀ i ∉ s, x i = 0) ∧ ∑ i, x i = 1 := by
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
    obtain ⟨s, hs, rfl⟩ := ht
    refine ⟨s, hs, ?_⟩
    refine convexHull_min (t := {y : ι →₀ ℝ | (∀ i, 0 ≤ y i) ∧ (∀ i ∉ s, y i = 0) ∧ ∑ i, y i = 1})
      ?_ ?_ hxt
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
      · rw [Finsupp.single_apply]; split_ifs <;> norm_num
      · rw [Finsupp.single_apply, if_neg]; rintro rfl; exact hj hi
      · simp [Finsupp.single_apply]
    · intro y hy z hz a b ha hb hab
      refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hy.1 i)) (mul_nonneg hb (hz.1 i))
      · simp [hy.2.1 i hi, hz.2.1 i hi]
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy.2.2, hz.2.2]
        linarith
  · rintro ⟨s, hs, hnn, hout, hsum⟩
    refine mem_space_iff.2 ⟨s.image fun i => Finsupp.single i (1 : ℝ), ⟨s, hs, rfl⟩, ?_⟩
    have hx : x = ∑ i ∈ s, x i • Finsupp.single i (1 : ℝ) := by
      ext j
      by_cases hj : j ∈ s
      · simp [Finsupp.single_apply, hj]
      · simp [Finsupp.single_apply, hj, hout j hj]
    rw [hx]
    refine (convex_convexHull ℝ _).sum_mem (fun i _ => hnn i) ?_ fun i hi =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hout i hi

omit [DecidableEq E] in
/-- A piecewise linear homeomorphism onto a standard realisation, in coordinates. -/
theorem exists_coordinates_of_plEquiv {n : ℕ} {L : SimplicialComplex ℝ E}
    {S : SimplicialComplex ℝ (Fin n →₀ ℝ)} (e : PLEquiv L S) :
    ∃ f : E → Fin n → ℝ, ContinuousOn f L.space ∧ InjOn f L.space ∧
      f '' L.space = (fun y i => y i) '' S.space := by
  classical
  let f : E → Fin n → ℝ := fun x =>
    if hx : x ∈ L.space then fun i => (e.toFun ⟨x, hx⟩ : Fin n →₀ ℝ) i else 0
  have hf : ∀ x : L.space, f x = fun i => (e.toFun x : Fin n →₀ ℝ) i := fun x => dif_pos x.2
  refine ⟨f, continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx y hy h => ?_, ?_⟩
  · refine IsPLMap.continuous (K := L) ?_
    obtain ⟨hfin, T, hT, hTL, hg⟩ := e.isPLMap_toFun
    refine ⟨hfin, T, hT, hTL, fun s hs => ?_⟩
    obtain ⟨g, hg⟩ := hg s hs
    exact ⟨(Finsupp.lcoeFun (R := ℝ)).toAffineMap.comp g, fun x hx =>
      (hf x).trans (congrArg (fun (y : Fin n →₀ ℝ) i => y i) (hg x hx))⟩
  · rw [hf ⟨x, hx⟩, hf ⟨y, hy⟩] at h
    exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext (DFunLike.ext _ _ (congrFun h))))
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, (e.toFun ⟨x, hx⟩).2, (hf ⟨x, hx⟩).symm⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e.invFun ⟨z, hz⟩, (e.invFun ⟨z, hz⟩).2, ?_⟩
      rw [hf, e.right_inv]

variable [FiniteDimensional ℝ E]

/-- With the link carried injectively onto the unit part of a cone, the open star is a chart. -/
theorem exists_chart_of_link (hK : K.faces.Finite) (hv : {v} ∈ K.faces) {ι : E → Fin 3 → ℝ}
    (hιc : ContinuousOn ι (baseSet (starComplex K v) v))
    (hιi : InjOn ι (baseSet (starComplex K v) v))
    {C : Set (Fin 3 → ℝ)} (hC0 : 0 ∈ C) (hC : ∀ y ∈ C, ∀ s : ℝ, 0 ≤ s → s • y ∈ C)
    {g : (Fin 3 → ℝ) → ℝ} (hg : Continuous g)
    (hgs : ∀ (s : ℝ) y, 0 ≤ s → g (s • y) = s * g y) (hgpos : ∀ y ∈ C, y ≠ 0 → 0 < g y)
    (himg : ι '' baseSet (starComplex K v) v = {y | y ∈ C ∧ g y = 1})
    (c : Fin 3 → ℝ) (hc : ∀ y, g y < 1 → (y ∈ C ↔ 0 ≤ (y + c) 0)) :
    ∃ e : OpenPartialHomeomorph K.space (EuclideanHalfSpace 3),
      e.source = {x : K.space | 0 < bary K v x} := by
  classical
  set B := baseSet (starComplex K v) v
  set St := (starComplex K v).space
  have hg0 : g 0 = 0 := by simpa using hgs 0 0 le_rfl
  have hι : ∀ b ∈ B, ι b ∈ C ∧ g (ι b) = 1 := fun b hb => himg.subset ⟨b, hb, rfl⟩
  have hStK : St ⊆ K.space := starComplex_space_subset
  have hStc : IsCompact St := (hK.subset fun _ hs => hs.1).isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hBc : IsCompact B := (hK.subset fun _ hs => hs.1.1).isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  let base : E → E := fun x => v + (1 - bary K v x)⁻¹ • (x - v)
  let H : E → Fin 3 → ℝ := fun x => (1 - bary K v x) • ι (base x)
  have hbase : ∀ x ∈ St, bary K v x < 1 → base x ∈ B := fun x hx h => exists_base_of_bary hx h
  have hone : ∀ x ∈ St, bary K v x = 1 → x = v := fun x hx h => eq_of_bary_eq_one (hStK hx) h
  have hH1 : ∀ x, bary K v x = 1 → H x = 0 := fun x h => by simp [H, h]
  have hHC : ∀ x ∈ St, H x ∈ C ∧ g (H x) = 1 - bary K v x := fun x hx => by
    rcases (bary_le_one (v := v) (hStK hx)).lt_or_eq with h | h
    · obtain ⟨h1, h2⟩ := hι _ (hbase x hx h)
      exact ⟨hC _ h1 _ (by linarith), by rw [hgs _ _ (by linarith), h2, mul_one]⟩
    · rw [hH1 x h, hg0, h, sub_self]
      exact ⟨hC0, rfl⟩
  have hbary : ContinuousOn (bary K v) St := (continuousOn_bary hK v).mono hStK
  have hHc : ContinuousOn H St := by
    intro x hx
    rcases (bary_le_one (v := v) (hStK hx)).lt_or_eq with h | h
    · have hs : St ∩ bary K v ⁻¹' Iio 1 ∈ 𝓝[St] x :=
        Filter.inter_mem self_mem_nhdsWithin (hbary x hx (Iio_mem_nhds h))
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hs
      have hb : ContinuousOn (bary K v) (St ∩ bary K v ⁻¹' Iio 1) := hbary.mono inter_subset_left
      refine ((continuousOn_const.sub hb).smul (hιc.comp (continuousOn_const.add
        (((continuousOn_const.sub hb).inv₀ fun y hy => ?_).smul
          (continuousOn_id.sub continuousOn_const))) fun y hy => hbase y hy.1 hy.2)) x ⟨hx, h⟩
      have : bary K v y < 1 := hy.2
      exact (sub_pos.2 this).ne'
    · obtain ⟨R, hR0, hR⟩ := (hBc.image_of_continuousOn hιc).isBounded.exists_pos_norm_le
      rw [ContinuousWithinAt, hH1 x h]
      refine squeeze_zero_norm' (a := fun y => (1 - bary K v y) * R) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        rcases (bary_le_one (v := v) (hStK hy)).lt_or_eq with h' | h'
        · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_left (hR _ ⟨_, hbase y hy h', rfl⟩) (by linarith)
        · rw [hH1 y h', norm_zero, h', sub_self, zero_mul]
      · have := ((continuousWithinAt_const (b := (1 : ℝ))).sub (hbary x hx)).mul
          (continuousWithinAt_const (b := R) (s := St) (x := x))
        simpa [ContinuousWithinAt, h, Pi.sub_def, Pi.mul_def] using this
  have hHi : InjOn H St := fun x hx y hy he => by
    have hb : bary K v x = bary K v y := by linarith [(hHC x hx).2, (hHC y hy).2, congrArg g he]
    rcases (bary_le_one (v := v) (hStK hx)).lt_or_eq with h | h
    · have h' := hιi (hbase x hx h) (hbase y hy (hb ▸ h))
        (smul_right_injective _ (show (1 - bary K v x) ≠ 0 by linarith) (by
          simpa only [H, ← hb] using he))
      simpa [base, ← hb, show (1 - bary K v x) ≠ 0 by linarith] using h'
    · rw [hone x hx h, hone y hy (hb ▸ h)]
  have hsurj : ∀ y ∈ C, g y < 1 → ∃ x ∈ St, H x = y := fun y hy hy1 => by
    rcases eq_or_ne y 0 with rfl | hne
    · refine ⟨v, mem_space_iff.2 ⟨{v}, ⟨hv, by simpa using hv⟩, by simp⟩, hH1 v (bary_self hv)⟩
    have hs := hgpos y hy hne
    obtain ⟨b, hb, hby⟩ := himg.superset (show (g y)⁻¹ • y ∈ {y | y ∈ C ∧ g y = 1} from
      ⟨hC y hy _ (by positivity), by rw [hgs _ _ (by positivity), inv_mul_cancel₀ hs.ne']⟩)
    obtain ⟨hm, hbm⟩ := add_smul_mem_starComplex hb (t := g y) ⟨hs.le, hy1.le⟩
    refine ⟨_, hm, ?_⟩
    simp only [H, base, hbm, sub_sub_cancel, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul, add_sub_cancel, hby, mul_inv_cancel₀ hs.ne']
  -- the chart
  let U : Set K.space := {x | 0 < bary K v x}
  have hUo : IsOpen U := isOpen_Ioi.preimage (continuousOn_bary hK v).domRestrict
  have hUSt : ∀ x : U, (x.1 : E) ∈ St := fun x => mem_starComplex_of_bary_pos x.1.2 x.2
  have : CompactSpace St := isCompact_iff_compactSpace.1 hStc
  have hemb : IsEmbedding (St.domRestrict H) :=
    (hHc.domRestrict.isClosedEmbedding hHi.injective).isEmbedding
  have hg1 : ∀ x : U, g (H x.1) < 1 := fun x => by
    rw [(hHC _ (hUSt x)).2]
    linarith [show (0 : ℝ) < bary K v x.1 from x.2]
  let P : U → EuclideanHalfSpace 3 := fun x => ⟨WithLp.toLp 2 (H x.1 + c),
    (hc _ (hg1 x)).1 (hHC _ (hUSt x)).1⟩
  have hPe : IsEmbedding P := by
    refine IsEmbedding.of_comp (g := Subtype.val) (Continuous.subtype_mk ?_ _)
      continuous_subtype_val ?_
    · exact (PiLp.continuous_toLp 2 _).comp (((hHc.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) hUSt)).add continuous_const)
    · exact ((PiLp.homeomorph 2 fun _ : Fin 3 => ℝ).symm.isEmbedding.comp
        ((Homeomorph.addRight c).isEmbedding.comp (hemb.comp (IsEmbedding.of_comp
          (f := fun x : U => (⟨x.1, hUSt x⟩ : St)) (by fun_prop) continuous_subtype_val
            (show IsEmbedding fun x : U => (x.1 : E) from
              IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)))))
  have hPr : range P = {z | g (WithLp.ofLp z.1 - c) < 1} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      simpa [P] using hg1 x
    · intro hz
      obtain ⟨x, hx, hxz⟩ := hsurj _ ((hc _ hz).2 (by simpa using z.2)) hz
      have hb : 0 < bary K v x := by
        have := (hHC x hx).2
        rw [hxz] at this
        linarith [show g (WithLp.ofLp z.1 - c) < 1 from hz]
      exact ⟨⟨⟨x, hStK hx⟩, hb⟩, Subtype.ext (by simp [P, hxz])⟩
  have hP : IsOpenEmbedding P := ⟨hPe, hPr ▸ isOpen_lt (hg.comp
    (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).sub continuous_const))
      continuous_const⟩
  have : Nonempty U := ⟨⟨⟨v, mem_space_iff.2 ⟨{v}, hv, by simp⟩⟩, by
    show 0 < bary K v v
    rw [bary_self hv]; exact one_pos⟩⟩
  refine ⟨(hUo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val).symm.trans
    (hP.toOpenPartialHomeomorph P), ?_⟩
  ext x
  simp [U]

/-- A finite complex whose vertex links are spheres or balls of dimension two is a topological
three-manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_of_links (hK : K.IsCombinatorialManifoldWithBoundary 3) :
    IsTopologicalManifoldWithBoundary 3 K.space := by
  classical
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K x.2
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hvK : {v} ∈ K.faces :=
    K.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  have hxv : 0 < bary K v x := (bary_pos_iff hs hxs v).2 hv
  suffices ∃ e : OpenPartialHomeomorph K.space (EuclideanHalfSpace 3),
      e.source = {y : K.space | 0 < bary K v y} by
    obtain ⟨e, he⟩ := this
    exact ⟨e, he ▸ hxv⟩
  have hcont : ∀ f : E → Fin 4 → ℝ, ContinuousOn f (K.link {v}).space →
      ContinuousOn (fun b => ![f b 1 - f b 0, f b 2 - f b 0, f b 3 - f b 0]) (K.link {v}).space :=
    fun f hf => (show Continuous fun y : Fin 4 → ℝ => ![y 1 - y 0, y 2 - y 0, y 3 - y 0] by
      fun_prop).comp_continuousOn hf
  rcases hK.2 v (mem_vertices.2 hvK) with hS | hD
  · -- a sphere: space, by the differences of the four coordinates
    obtain ⟨e⟩ := hS
    obtain ⟨f, hfc, hfi, hfr⟩ := exists_coordinates_of_plEquiv e
    rw [space_link_eq_baseSet] at hfc hfi hfr hcont
    let μ : (Fin 3 → ℝ) → ℝ := fun u => min 0 (min (u 0) (min (u 1) (u 2)))
    let g : (Fin 3 → ℝ) → ℝ := fun u => u 0 + u 1 + u 2 - 4 * μ u
    have hmem : ∀ b ∈ baseSet (starComplex K v) v,
        (∀ i, 0 ≤ f b i) ∧ (∃ i, f b i = 0) ∧ ∑ i, f b i = 1 := fun b hb => by
      obtain ⟨z, hz, he⟩ := hfr.subset ⟨b, hb, rfl⟩
      obtain ⟨t, ⟨-, hne⟩, h1, h2, h3⟩ := (mem_space_onFinsupp_iff _).1 hz
      obtain ⟨i, hi⟩ : ∃ i, i ∉ t := by
        by_contra! h
        exact hne (Finset.eq_univ_of_forall h)
      rw [← he]
      exact ⟨h1, ⟨i, h2 i hi⟩, h3⟩
    have hμ : ∀ b ∈ baseSet (starComplex K v) v,
        μ ![f b 1 - f b 0, f b 2 - f b 0, f b 3 - f b 0] = - f b 0 := fun b hb => by
      obtain ⟨h1, ⟨i, hi⟩, -⟩ := hmem b hb
      refine le_antisymm ?_ (le_min (by linarith [h1 0]) (le_min (by simpa using h1 1)
        (le_min (by simpa using h1 2) (by simpa using h1 3))))
      fin_cases i <;> simp_all [μ]
    refine exists_chart_of_link (C := univ) hK.1 hvK (hcont f hfc) (fun a ha b hb h => ?_)
      trivial (fun _ _ _ _ => trivial) (g := g) (by fun_prop) (fun s y hs => ?_)
      (fun y _ hy => ?_) ?_ (Pi.single 0 1) fun y hy => iff_of_true trivial ?_
    · have h0 : f a 0 = f b 0 := neg_inj.1 ((hμ a ha).symm.trans ((congrArg μ h).trans (hμ b hb)))
      refine hfi ha hb (funext fun i => ?_)
      have := congrFun h
      fin_cases i
      · exact h0
      · simpa [h0] using this 0
      · simpa [h0] using this 1
      · simpa [h0] using this 2
    · simp only [g, μ, Pi.smul_apply, smul_eq_mul]
      have h0 : ∀ a, min 0 (s * a) = s * min 0 a := fun a => by
        rw [mul_min_of_nonneg _ _ hs, mul_zero]
      rw [← mul_min_of_nonneg _ _ hs, ← mul_min_of_nonneg _ _ hs, h0]
      ring
    · have h := fun i (h : μ y = y i) => h
      have hle : μ y ≤ 0 ∧ μ y ≤ y 0 ∧ μ y ≤ y 1 ∧ μ y ≤ y 2 := by simp [μ]
      show 0 < y 0 + y 1 + y 2 - 4 * μ y
      by_contra! hh
      refine hy (funext fun i => ?_)
      fin_cases i <;> simp <;> linarith
    · ext y
      simp only [mem_univ, true_and, mem_ofPred_eq]
      constructor
      · rintro ⟨b, hb, rfl⟩
        obtain ⟨-, -, h3⟩ := hmem b hb
        simp only [g, hμ b hb]
        simp [Fin.sum_univ_four] at h3 ⊢
        linarith
      · intro hy
        let z : Fin 4 → ℝ := ![-μ y, y 0 - μ y, y 1 - μ y, y 2 - μ y]
        have hz : z ∈ f '' baseSet (starComplex K v) v := by
          rw [hfr]
          refine ⟨Finsupp.equivFunOnFinite.symm z, (mem_space_onFinsupp_iff _).2 ?_, by simp⟩
          have hle : μ y ≤ 0 ∧ μ y ≤ y 0 ∧ μ y ≤ y 1 ∧ μ y ≤ y 2 := by simp [μ]
          obtain ⟨i, hi⟩ : ∃ i, z i = 0 := by
            rcases min_choice (0 : ℝ) (min (y 0) (min (y 1) (y 2))) with h | h
            · exact ⟨0, by simp [z, μ, h]⟩
            rcases min_choice (y 0) (min (y 1) (y 2)) with h' | h'
            · exact ⟨1, by simp [z, μ, h, h']⟩
            rcases min_choice (y 1) (y 2) with h'' | h''
            · exact ⟨2, show y 1 - μ y = 0 by simp only [μ]; rw [h, h', h'', sub_self]⟩
            · exact ⟨3, show y 2 - μ y = 0 by simp only [μ]; rw [h, h', h'', sub_self]⟩
          refine ⟨Finset.univ.erase i,
            ⟨?_, fun h => Finset.notMem_erase i _ (h ▸ Finset.mem_univ i)⟩,
            fun j => ?_, fun j hj => ?_, ?_⟩
          · exact Finset.card_pos.1 (by simp)
          · fin_cases j <;> simp [z] <;> linarith
          · rw [show j = i by simpa using hj]; simpa using hi
          · simp only [g] at hy
            simp [Fin.sum_univ_four, z]
            linarith
        obtain ⟨b, hb, hbz⟩ := hz
        refine ⟨b, hb, ?_⟩
        simp only [hbz, z]
        ext i; fin_cases i <;> simp
    · have hle : μ y ≤ 0 ∧ μ y ≤ y 0 ∧ μ y ≤ y 1 ∧ μ y ≤ y 2 := by simp [μ]
      simp [g] at hy ⊢
      linarith
  · -- a ball: a half-space, the first coordinate being the least one
    obtain ⟨e⟩ := hD
    obtain ⟨f, hfc, hfi, hfr⟩ := exists_coordinates_of_plEquiv e
    rw [space_link_eq_baseSet] at hfc hfi hfr
    let μ : (Fin 3 → ℝ) → ℝ := fun u => min 0 (min (u 1) (u 2))
    let g : (Fin 3 → ℝ) → ℝ := fun u => 3 * (u 0 - μ u) + u 1 + u 2
    let T : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => ![min (y 0) (min (y 1) (y 2)), y 1 - y 0, y 2 - y 0]
    have hμT : ∀ y, μ (T y) = min (y 0) (min (y 1) (y 2)) - y 0 := fun y => by
      simp only [μ, T, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [← min_sub_sub_right (y 0) (min (y 1) (y 2)), sub_self, min_sub_sub_right]
    have hTi : Injective T := fun y z h => by
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      have hm := (hμT y).symm.trans ((congrArg μ h).trans (hμT z))
      simp [T] at h0 h1 h2
      funext i; fin_cases i <;> simp <;> linarith
    refine exists_chart_of_link (C := {y | 0 ≤ y 0}) hK.1 hvK (ι := T ∘ f)
      ((show Continuous T by fun_prop).comp_continuousOn hfc) (hTi.comp_injOn hfi)
      (le_refl (0 : ℝ)) (fun y hy s hs => mul_nonneg hs hy) (g := g) (by fun_prop)
      (fun s y hs => ?_) (fun y hy0 hy => ?_) ?_ 0 (fun y _ => by simp)
    · simp only [g, μ, Pi.smul_apply, smul_eq_mul]
      rw [← mul_min_of_nonneg _ _ hs,
        show min 0 (s * min (y 1) (y 2)) = s * min 0 (min (y 1) (y 2)) by
          simp [mul_min_of_nonneg _ _ hs]]
      ring
    · have hle : μ y ≤ 0 ∧ μ y ≤ y 1 ∧ μ y ≤ y 2 := by simp [μ]
      have hy0' : 0 ≤ y 0 := hy0
      show 0 < 3 * (y 0 - μ y) + y 1 + y 2
      by_contra! hh
      refine hy (funext fun i => ?_)
      fin_cases i <;> simp <;> linarith
    · rw [image_comp, hfr]
      ext y
      simp only [mem_image, mem_ofPred_eq, exists_exists_and_eq_and]
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨t, -, h1, -, h3⟩ := (mem_space_onFinsupp_iff _).1 hz
        simp only [g, hμT]
        simp [Fin.sum_univ_three, T] at h3 ⊢
        exact ⟨⟨h1 0, h1 1, h1 2⟩, by linarith⟩
      · rintro ⟨hy0, hy1⟩
        refine ⟨Finsupp.equivFunOnFinite.symm ![y 0 - μ y, y 0 - μ y + y 1, y 0 - μ y + y 2],
          (mem_space_onFinsupp_iff _).2 ⟨Finset.univ, ?_, ?_, by simp, ?_⟩, ?_⟩
        · exact Finset.univ_nonempty
        · have hle : μ y ≤ 0 ∧ μ y ≤ y 1 ∧ μ y ≤ y 2 := by simp [μ]
          intro j; fin_cases j <;> simp <;> linarith
        · simp only [g] at hy1
          simp [Fin.sum_univ_three]
          linarith
        · have : min (y 0 - μ y) (min (y 0 - μ y + y 1) (y 0 - μ y + y 2)) = y 0 := by
            rw [min_add_add_left]
            nth_rw 1 [← add_zero (y 0 - μ y)]
            rw [min_add_add_left]
            simp [μ]
          ext i; fin_cases i <;> simp [T, this]

end Canon.GluingSpines

end
