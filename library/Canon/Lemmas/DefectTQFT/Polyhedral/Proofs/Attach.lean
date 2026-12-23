/-
Quotients of triangulated spaces that fold a full subcomplex onto a polyhedron.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Proofs.Pullback

/-!
# Attaching a triangulated space to a polyhedron

Let a space `X` be the union of a polyhedron `A` and the image of a triangulated space `R` under a
map `π` that is injective off `A`.  Let the part of `R` over `A` be a full subcomplex, and let the
embedding of `A` in a space `F` be affine and injective on its simplices.  Then the embedding of `A`
extends to one of `X` whose image is a polyhedron.

Route: the new coordinates of a point are the minima of its barycentric coordinates with the
weight of the vertices off the subcomplex; they vanish on `A`, and fix the simplex of a point off
`A`.

## Main results

* `Canon.exists_polyhedral_attaching`
-/

open Set Filter Topology AbstractSimplicialComplex Geometry.SimplicialComplex PiecewiseLinear

namespace Canon

/-- A combination of points that is injective on the simplices of a full subcomplex fixes, with the
coordinates at the other vertices, the points of a simplex. -/
theorem eq_of_linearCombination_eq {ι F : Type*} [Fintype ι] [AddCommGroup F] [Module ℝ F]
    {K : AbstractSimplicialComplex ι} {S : Finset ι} {w : ι → F} (hw : ∀ i ∉ S, w i = 0)
    (hinj : ∀ t ∈ K.faces, t ⊆ S → InjOn (Fintype.linearCombination ℝ w) (closedFace t))
    {s : Finset ι} (hs : s ∈ K.faces) {y y' : ι → ℝ} (hy : y ∈ closedFace s)
    (hy' : y' ∈ closedFace s) (hout : ∀ i ∉ S, y i = y' i)
    (h : Fintype.linearCombination ℝ w y = Fintype.linearCombination ℝ w y') : y = y' := by
  classical
  have hsum : ∑ i ∈ S, y i = ∑ i ∈ S, y' i := by
    have h1 := hy.1.2.trans hy'.1.2.symm
    rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (fun i => y' i),
      Finset.sum_congr rfl fun i hi => hout i (Finset.mem_compl.1 hi)] at h1
    exact add_right_cancel h1
  set c := ∑ i ∈ S, y i
  have hc : 0 ≤ c := Finset.sum_nonneg fun i _ => hy.1.1 i
  rcases hc.eq_or_lt with hc | hc
  · refine funext fun i => if hi : i ∈ S then ?_ else hout i hi
    rw [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy.1.1 i).1 hc.symm i hi,
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hy'.1.1 i).1 (hsum ▸ hc.symm) i hi]
  -- the parts in `S`, of total weight one
  let u (y : ι → ℝ) (i : ι) : ℝ := if i ∈ S then c⁻¹ * y i else 0
  have hu {y : ι → ℝ} (hy : y ∈ closedFace s) (hyc : ∑ i ∈ S, y i = c) :
      u y ∈ closedFace (s ∩ S) ∧
        Fintype.linearCombination ℝ w (u y) = c⁻¹ • Fintype.linearCombination ℝ w y := by
    refine ⟨⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩, ?_⟩
    · by_cases hi : i ∈ S
      · exact (mul_nonneg (inv_nonneg.2 hc.le) (hy.1.1 i)).trans_eq (if_pos hi).symm
      · exact (if_neg hi).ge
    · rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, hyc, inv_mul_cancel₀ hc.ne']
    · by_cases hiS : i ∈ S
      · exact (if_pos hiS).trans (mul_eq_zero_of_right _ (hy.2 i fun his =>
          hi (Finset.mem_inter.2 ⟨his, hiS⟩)))
      · exact if_neg hiS
    · rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · rw [smul_smul]
        exact congrArg (· • w i) (if_pos hi)
      · rw [hw i hi, smul_zero, smul_zero, smul_zero]
  have hne : (s ∩ S).Nonempty := by
    obtain ⟨i, hi, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc.ne'
    exact ⟨i, Finset.mem_inter.2 ⟨mem_of_mem_closedFace_of_ne_zero hy h0, hi⟩⟩
  have huu := hinj _ ((K.isRelLowerSet_faces hs).2 Finset.inter_subset_left hne)
    Finset.inter_subset_right (hu hy rfl).1 (hu hy' hsum.symm).1
    ((hu hy rfl).2.trans (h ▸ (hu hy' hsum.symm).2.symm))
  refine funext fun i => if hi : i ∈ S then ?_ else hout i hi
  have := congrFun huu i
  simp only [u, if_pos hi] at this
  exact mul_left_cancel₀ (inv_ne_zero hc.ne') this

variable {R X F : Type*} [TopologicalSpace R] [TopologicalSpace X] [T2Space X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Attaching a triangulated space to a polyhedron.** An embedding `a` of a part `A` of `X` as a
polyhedron extends to one of `X`, if the rest of `X` is covered by a map of a triangulated space
that is injective off `A`, the part over `A` is a full subcomplex, and `a` is affine and injective
on its simplices. -/
theorem exists_polyhedral_attaching (T : TriangulationB R) {π : R → X} (hπ : Continuous π)
    {A : Set X} (hcov : ∀ x ∉ A, x ∈ range π) (hoff : ∀ r r', π r = π r' → π r ∉ A → r = r')
    {S : Finset (Fin T.numVertices)}
    (hS : ∀ z : T.complex.stdRealization, π (T.toHomeomorph z) ∈ A ↔ ∀ i ∉ S, z.1 i = 0)
    {a : X → F} (hAc : IsClosed A) (hac : ContinuousOn a A) (ha : InjOn a A)
    (hap : IsCompactPolyhedron (a '' A)) {w : Fin T.numVertices → F} (hw : ∀ i ∉ S, w i = 0)
    (haw : ∀ z : T.complex.stdRealization, π (T.toHomeomorph z) ∈ A →
      a (π (T.toHomeomorph z)) = Fintype.linearCombination ℝ w z.1)
    (hinj : ∀ t ∈ T.faces, t ⊆ S → InjOn (Fintype.linearCombination ℝ w) (closedFace t)) :
    ∃ φ : X → (Fin T.numVertices → ℝ) × F, Continuous φ ∧ Function.Injective φ ∧
      IsCompactPolyhedron (range φ) ∧ (∀ x ∈ A, φ x = (0, a x)) ∧ ∀ x, (φ x).1 = 0 → x ∈ A := by
  classical
  have : CompactSpace R :=
    have : CompactSpace T.complex.stdRealization := inferInstance
    T.toHomeomorph.compactSpace
  let σ (y : Fin T.numVertices → ℝ) : ℝ := ∑ i ∈ Sᶜ, y i
  let Φ (y : Fin T.numVertices → ℝ) : (Fin T.numVertices → ℝ) × F :=
    (fun i => min (y i) (σ y), Fintype.linearCombination ℝ w y)
  have hσc : Continuous σ := by fun_prop
  have hΦc : Continuous Φ := (continuous_pi fun i => (continuous_apply i).min hσc).prodMk
    (LinearMap.continuous_of_finiteDimensional _)
  have hΦs (P : Set (Fin T.numVertices → ℝ)) : IsAffineSelectionOn Φ P := by
    refine (FurtherTheory.SmoothTriangulation.isAffineSelectionOn_pi fun i => ?_).prodMk
      (isAffineSelectionOn_affine (Fintype.linearCombination ℝ w).toAffineMap P)
    refine (isAffineSelectionOn_affine
      (LinearMap.proj i : (Fin T.numVertices → ℝ) →ₗ[ℝ] ℝ).toAffineMap P).min ?_
    refine (isAffineSelectionOn_affine (∑ i ∈ Sᶜ, (LinearMap.proj i :
      (Fin T.numVertices → ℝ) →ₗ[ℝ] ℝ)).toAffineMap P).congr fun y _ => ?_
    simp [σ]
  have hle {y : Fin T.numVertices → ℝ} (hy : ∀ i, 0 ≤ y i) {i : Fin T.numVertices} (hi : i ∉ S) :
      min (y i) (σ y) = y i :=
    min_eq_left (Finset.single_le_sum (fun j _ => hy j) (Finset.mem_compl.2 hi))
  have hnn (z : T.complex.stdRealization) (i) : 0 ≤ z.1 i :=
    (T.complex.realization_subset_stdSimplex z.2).1 i
  have hσ0 {z : T.complex.stdRealization} (hz : ∀ i ∉ S, z.1 i = 0) : (Φ z.1).1 = 0 :=
    funext fun i => by
      change min (z.1 i) (∑ i ∈ Sᶜ, z.1 i) = 0
      rw [Finset.sum_eq_zero fun i hi => hz i (Finset.mem_compl.1 hi), min_eq_right (hnn z i)]
  have hA {z : T.complex.stdRealization} : (Φ z.1).1 = 0 ↔ π (T.toHomeomorph z) ∈ A :=
    ⟨fun h => (hS z).2 fun i hi => (hle (hnn z) hi).symm.trans (congrFun h i),
      fun h => hσ0 ((hS z).1 h)⟩
  have hval {z : T.complex.stdRealization} (hz : π (T.toHomeomorph z) ∈ A) :
      Φ z.1 = (0, a (π (T.toHomeomorph z))) := Prod.ext (hA.2 hz) (haw z hz).symm
  have hΦinj {z z' : T.complex.stdRealization} (h : Φ z.1 = Φ z'.1) :
      π (T.toHomeomorph z) = π (T.toHomeomorph z') := by
    by_cases hz : π (T.toHomeomorph z) ∈ A
    · have hz' := hA.1 ((congrArg Prod.fst h).symm.trans (hA.2 hz))
      exact ha hz hz' (congrArg Prod.snd ((hval hz).symm.trans (h.trans (hval hz'))))
    have hout (i) (hi : i ∉ S) : z.1 i = z'.1 i := by
      rw [← hle (hnn z) hi, ← hle (hnn z') hi]
      exact congrFun (congrArg Prod.fst h) i
    have hσ : σ z.1 = σ z'.1 :=
      Finset.sum_congr rfl fun i hi => hout i (Finset.mem_compl.1 hi)
    have hpos : 0 < σ z.1 := (Finset.sum_nonneg fun i _ => hnn z i).lt_of_ne' fun h0 => hz <|
      (hS z).2 fun i hi => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn z i).1 h0 i
        (Finset.mem_compl.2 hi)
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 z.2
    have hzs' : z'.1 ∈ closedFace s := by
      refine ⟨T.complex.realization_subset_stdSimplex z'.2, fun i hi => ?_⟩
      have h1 : min (z.1 i) (σ z.1) = min (z'.1 i) (σ z'.1) :=
        congrFun (congrArg Prod.fst h) i
      rw [hzs.2 i hi, min_eq_left hpos.le, ← hσ] at h1
      exact (min_eq_iff.1 h1.symm).elim (fun h => h.1) fun h => absurd h.1 hpos.ne'
    exact congrArg (fun z => π (T.toHomeomorph z)) (Subtype.ext
      (eq_of_linearCombination_eq hw hinj hs hzs hzs' hout (congrArg Prod.snd h)))
  let φ (x : X) := if h : x ∈ range π then Φ (T.toHomeomorph.symm h.choose).1 else (0, a x)
  have hφ (r : R) : φ (π r) = Φ (T.toHomeomorph.symm r).1 := by
    have hr : π r ∈ range π := mem_range_self r
    refine (dif_pos hr).trans ?_
    by_cases hrA : π r ∈ A
    · have hrA' : π hr.choose ∈ A := hr.choose_spec.symm ▸ hrA
      rw [hval (by simpa using hrA'), hval (by simpa using hrA), T.toHomeomorph.apply_symm_apply,
        T.toHomeomorph.apply_symm_apply, hr.choose_spec]
    · exact congrArg (fun r => Φ (T.toHomeomorph.symm r).1)
        (hoff _ _ hr.choose_spec fun hA => hrA (hr.choose_spec ▸ hA))
  have hφA {x : X} (hx : x ∈ A) : φ x = (0, a x) := by
    by_cases hr : x ∈ range π
    · obtain ⟨r, rfl⟩ := hr
      rw [hφ, hval (by simpa using hx), T.toHomeomorph.apply_symm_apply]
    · exact dif_neg hr
  have hφ0 {x : X} (hx : (φ x).1 = 0) : x ∈ A := by
    by_contra hxA
    obtain ⟨r, rfl⟩ := hcov x hxA
    rw [hφ] at hx
    exact hxA (by simpa using hA.1 hx)
  refine ⟨φ, ?_, fun x x' h => ?_, ?_, fun x hx => hφA hx, fun x hx => hφ0 hx⟩
  · have hq : IsQuotientMap (rangeFactorization π) :=
      (hπ.subtype_mk _).isClosedMap.isQuotientMap (hπ.subtype_mk _) rangeFactorization_surjective
    have h1 : ContinuousOn φ (range π) := by
      rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
      exact (hΦc.comp (continuous_subtype_val.comp T.toHomeomorph.symm.continuous)).congr
        fun r => (hφ r).symm
    have h2 : ContinuousOn φ A := (continuousOn_const.prodMk hac).congr fun x hx => hφA hx
    rw [← continuousOn_univ]
    refine (h1.union_of_isClosed h2 (isCompact_range hπ).isClosed hAc).mono fun x _ => ?_
    exact or_iff_not_imp_right.2 (hcov x)
  · by_cases hx : x ∈ A
    · have hx' := hφ0 ((congrArg Prod.fst h).symm.trans (congrArg Prod.fst (hφA hx)))
      exact ha hx hx' (congrArg Prod.snd ((hφA hx).symm.trans (h.trans (hφA hx'))))
    · have hx' : x' ∉ A := fun hx' => hx
        (hφ0 ((congrArg Prod.fst h).trans (congrArg Prod.fst (hφA hx'))))
      obtain ⟨r, rfl⟩ := hcov x hx
      obtain ⟨r', rfl⟩ := hcov x' hx'
      simpa using hΦinj ((hφ r).symm.trans (h.trans (hφ r')))
  · have hpoly (t : T.faces) : IsCompactPolyhedron (Φ '' closedFace t) :=
      FurtherTheory.SmoothTriangulation.isCompactPolyhedron_image
        (isCompactPolyhedron_closedFace t.1) hΦc.continuousOn (hΦs _) fun y hy y' hy' h =>
          eq_of_linearCombination_eq hw hinj (K := T.complex) t.2 hy hy' (fun i hi => by
            rw [← hle hy.1.1 hi, ← hle hy'.1.1 hi]
            exact congrFun (congrArg Prod.fst h) i) (congrArg Prod.snd h)
    have hrange : range φ = (⋃ t : T.faces, Φ '' closedFace t) ∪ (fun y => (0, y)) '' (a '' A) := by
      refine Subset.antisymm ?_ (union_subset (iUnion_subset fun t => ?_) ?_)
      · rintro _ ⟨x, rfl⟩
        by_cases hx : x ∈ A
        · exact Or.inr ⟨a x, mem_image_of_mem a hx, (hφA hx).symm⟩
        · obtain ⟨r, rfl⟩ := hcov x hx
          obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 (T.toHomeomorph.symm r).2
          exact Or.inl (mem_iUnion.2 ⟨⟨t, ht⟩, _, hz, (hφ r).symm⟩)
      · rintro _ ⟨z, hz, rfl⟩
        refine ⟨π (T.toHomeomorph ⟨z, mem_iUnion₂.2 ⟨t, t.2, hz⟩⟩), ?_⟩
        rw [hφ, T.toHomeomorph.symm_apply_apply]
      · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hφA hx⟩
    rw [hrange]
    exact GluingSpines.isCompactPolyhedron_union (GluingSpines.isCompactPolyhedron_iUnion hpoly)
      (FurtherTheory.SmoothTriangulation.isCompactPolyhedron_image hap (by fun_prop)
        (isAffineSelectionOn_affine (LinearMap.inr ℝ (Fin T.numVertices → ℝ) F).toAffineMap _)
        fun y _ y' _ h => congrArg Prod.snd h)

end Canon
