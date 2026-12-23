/-
The boundary points of compact oriented one-manifolds, with their signs.
-/
import Canon.Geometry.Manifold.OrientedFace
import Canon.Lemmas.ComplementaryLemmas.QuadrantModels
import Canon.Lemmas.Bordism.CornerCharts
import Canon.Lemmas.Checks.OneManifoldComponents
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer

/-!
# The boundary points of a compact oriented one-manifold

A compact oriented one-manifold `M`, with charts in the quadrant `ℝ¹_+`, consists of intervals and
circles. So its boundary points come in pairs, the two ends of an interval: outward vectors are
positive at one of them and negative at the other.

## Main results

* `ComplementaryLemmas.OneManifoldBoundary.exists_ends`: the boundary points are the initial points and
  the end points of finitely many intervals.
* `ComplementaryLemmas.OneManifoldBoundary.even_card_boundary`: their number is even.
* `ComplementaryLemmas.OneManifoldBoundary.ncard_add_ncard`: two manifolds of dimension zero with an
  oriented cobordism between them have the same sum of signs.
-/

open Function Manifold Module Set
open scoped ContDiff Manifold

noncomputable section

namespace ComplementaryLemmas.OneManifoldBoundary

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanQuadrant 1) M]

/-- In dimension one the quadrant is the half-space. -/
theorem chartAt_mem_source (x : M) :
    chartAt (EuclideanQuadrant 1) x x ∈ (halfSpaceQuadrant 1).symm.source :=
  fun i hi => absurd (Subsingleton.elim i 0) hi

/-- An automorphism of the line that keeps a half-line keeps the orientations. -/
theorem map_eq_self_of_neg (A : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
    {v : EuclideanSpace ℝ (Fin 1)} (hv : v 0 < 0) (hA : A v 0 < 0)
    (u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) :
    _root_.Orientation.map _ A u = u := by
  have h : ∀ w : EuclideanSpace ℝ (Fin 1), w = (w 0 / v 0) • v := fun w => by
    ext i
    rw [Subsingleton.elim i 0]
    simp [hv.ne]
  refine map_eq_self_of_pos A (c := fun _ => A v 0 / v 0) (fun _ => div_pos_of_neg_of_neg hA hv)
    (fun w => ?_) u (by simp)
  ext i
  rw [Subsingleton.elim i 0]
  conv_lhs => rw [h w, map_smul]
  simp
  ring

section Signs

variable [IsManifold (modelWithCornersEuclideanQuadrant 1) 1 M]

/-- The orientation `o` at a boundary point `x` is that of the outward vectors. In the charts of the
manifold these are the negative ones. -/
def IsEnd (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant 1) M) (x : M) : Prop :=
  @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1)) _) (o.toFun x) (-Manifold.Orientation.line)

/-- An interval in `M` that is compatible with the orientations leads out of `M` at its end `1`. -/
theorem isEnd_iff {o : Manifold.Orientation (modelWithCornersEuclideanQuadrant 1) M}
    {g : Icc (0 : ℝ) 1 → M}
    (hg : IsLocalDiffeomorph (𝓡∂ 1) (modelWithCornersEuclideanQuadrant 1) ∞ g)
    (ho : (Manifold.Orientation.icc 0 1).Preserves o g) {t : Icc (0 : ℝ) 1}
    (ht : (𝓡∂ 1).IsBoundaryPoint t) : IsEnd o (g t) ↔ (t : ℝ) = 1 := by
  obtain ⟨A, hA, h⟩ := ho t
  obtain ⟨v, hv⟩ := exists_isOutwardPointing ht
  have hw := hv.map_mfderiv ((hg t).mdifferentiableAt (by simp))
    ((hg t).bijective_mfderiv (by simp)) (((hg t).isBoundaryPoint_iff (by simp)).1 ht)
  rw [← hA] at hw
  have h1 := ((isOutwardPointing_iff_apply_zero_neg t v).1 hv).2
  obtain ⟨⟨i, hi⟩, h2⟩ := (Bordism.Corners.isOutwardPointing_iff_quadrant (g t) (A v)).1 hw
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have key : @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1)) _) (o.toFun (g t))
      (if (t : ℝ) < 1 then Manifold.Orientation.line else -Manifold.Orientation.line) :=
    h.symm.trans ((Orientation.reindex_finCongr_rfl _ _).trans
      (map_eq_self_of_neg A h1 (h2 0 hi) _))
  have hne : Manifold.Orientation.line ≠ -Manifold.Orientation.line := Module.Ray.ne_neg_self _
  refine (Eq.congr_left key).trans ?_
  split_ifs with h3
  · exact iff_of_false hne h3.ne
  · exact iff_of_true rfl (le_antisymm t.2.2 (not_lt.1 h3))

end Signs

variable [T2Space M] [CompactSpace M] [IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ M]

/-- **The boundary points of a compact oriented one-manifold** are the initial points `p i` and the
end points `q i` of finitely many intervals. -/
theorem exists_ends (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant 1) M) :
    ∃ (a : ℕ) (p q : Fin a → M), Injective (Sum.elim p q) ∧
      range (Sum.elim p q) = (modelWithCornersEuclideanQuadrant 1).boundary M ∧
        (∀ i, ¬ IsEnd o (p i)) ∧ ∀ i, IsEnd o (q i) := by
  let J := modelWithCornersEuclideanQuadrant 1
  have hs := contMDiffOn_halfSpaceQuadrant_symm 1
  have hs' := contMDiffOn_halfSpaceQuadrant 1
  have h := chartAt_mem_source (M := M)
  let N := ModelChange (halfSpaceQuadrant 1).symm M h
  have : SecondCountableTopology (EuclideanQuadrant 1) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 1) // ∀ i, 0 ≤ x i})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanQuadrant 1) M
  have : IsManifold (𝓡∂ 1) ∞ N := ModelChange.isManifold J (𝓡∂ 1) (hs ∞) (hs' ∞) M h
  let e : M ≃ₘ^∞⟮J, 𝓡∂ 1⟯ N := ModelChange.diffeomorph J (𝓡∂ 1) (hs ∞) (hs' ∞) M h
  let oN : Manifold.Orientation (𝓡∂ 1) N := ModelChange.orientation (hs 1) (hs' 1) o
  have he : oN.Preserves o e.symm := ModelChange.preserves_equiv_symm (hs 1) (hs' 1) o
  obtain ⟨a, c, α, β, H⟩ := Checks.OneManifold.exists_areComponents
    { carrier := N, orientation := oN }
  let g : Fin a → Icc (0 : ℝ) 1 → M := fun i t => e.symm (α i t)
  have hα : ∀ i, IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ (M := Icc (0 : ℝ) 1) (N := N) (α i) :=
    fun i => (H.arc_isPart i).isLocalDiffeomorph
  have hα' : ∀ i, (Manifold.Orientation.icc 0 1).Preserves oN (α i) := fun i =>
    (H.arc_isPart i).preserves
  have hg : ∀ i, IsLocalDiffeomorph (𝓡∂ 1) J ∞ (g i) := fun i t =>
    IsLocalDiffeomorphAt.comp J M (hα i t) (e.symm.isLocalDiffeomorph _)
  have ho : ∀ i, (Manifold.Orientation.icc 0 1).Preserves o (g i) := fun i t =>
    (he (α i t)).comp (hα' i t) (e.symm.mdifferentiable (by simp) _)
      ((hα i).mdifferentiable (by simp) t)
  have hinj : ∀ {i i' t t'}, g i t = g i' t' → i = i' ∧ t = t' := fun he =>
    H.arc_injective (e.symm.injective he)
  have hI := @Checks.OneManifold.isBoundaryPoint_interval_iff
  have hb : ∀ i t, J.IsBoundaryPoint (g i t) ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1 := fun i t =>
    ((hg i t).isBoundaryPoint_iff (by simp)).symm.trans hI
  refine ⟨a, fun i => g i 0, fun i => g i 1, ?_, ?_, fun i hi => ?_, fun i => ?_⟩
  · exact Injective.sumElim (fun i j hij => (hinj hij).1) (fun i j hij => (hinj hij).1)
      fun i j hij => zero_ne_one (hinj hij).2
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨i | i, rfl⟩
      exacts [(hb i 0).2 (.inl rfl), (hb i 1).2 (.inr rfl)]
    · obtain ⟨⟨i, t⟩ | ⟨j, t⟩, ht⟩ := H.bijective.surjective (e x)
      · have ht' : g i t = x := e.symm_apply_eq.2 ht
        rcases (hb i t).1 (ht' ▸ hx) with h0 | h0
        · exact ⟨.inl i, (congrArg (g i) (Subtype.ext h0.symm)).trans ht'⟩
        · exact ⟨.inr i, (congrArg (g i) (Subtype.ext h0.symm)).trans ht'⟩
      · have ht' : β j t = e x := ht
        exact absurd (ht' ▸ ((e.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp)).1 hx)
          (H.not_isBoundaryPoint_circle j t)
  · exact zero_ne_one ((isEnd_iff (hg i) (ho i) (hI.2 (.inl rfl))).1 hi)
  · exact (isEnd_iff (hg i) (ho i) (hI.2 (.inr rfl))).2 rfl

/-- **A compact oriented one-manifold has an even number of boundary points.** -/
theorem even_card_boundary (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant 1) M) :
    Finite ((modelWithCornersEuclideanQuadrant 1).boundary M) ∧
      Even (Nat.card ((modelWithCornersEuclideanQuadrant 1).boundary M)) := by
  obtain ⟨a, p, q, hinj, hr, -, -⟩ := exists_ends o
  rw [← hr]
  refine ⟨inferInstance, a, ?_⟩
  rw [Nat.card_range_of_injective hinj]
  simp

/-- There are as many boundary points where outward vectors are positive as others. -/
theorem ncard_eq_ncard (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant 1) M) :
    {x ∈ (modelWithCornersEuclideanQuadrant 1).boundary M | IsEnd o x}.ncard =
      {x ∈ (modelWithCornersEuclideanQuadrant 1).boundary M | ¬ IsEnd o x}.ncard := by
  obtain ⟨a, p, q, hinj, hr, hp, hq⟩ := exists_ends o
  have h1 : {x ∈ range (Sum.elim p q) | IsEnd o x} = range q := by
    ext x
    constructor
    · rintro ⟨⟨i | i, rfl⟩, hi⟩
      exacts [absurd hi (hp i), ⟨i, rfl⟩]
    · rintro ⟨i, rfl⟩
      exact ⟨⟨.inr i, rfl⟩, hq i⟩
  have h2 : {x ∈ range (Sum.elim p q) | ¬ IsEnd o x} = range p := by
    ext x
    constructor
    · rintro ⟨⟨i | i, rfl⟩, hi⟩
      exacts [⟨i, rfl⟩, absurd (hq i) hi]
    · rintro ⟨i, rfl⟩
      exact ⟨⟨.inl i, rfl⟩, hp i⟩
  rw [← hr, h1, h2, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact (Nat.card_range_of_injective (hinj.comp Sum.inr_injective)).trans
    (Nat.card_range_of_injective (hinj.comp Sum.inl_injective)).symm

section Cobordism

variable {N N' : Type*} {i : N → M} {i' : N' → M}

omit [T2Space M] [CompactSpace M] [IsManifold (modelWithCornersEuclideanQuadrant 1) ∞ M] in
/-- The boundary points of a cobordism are those of its two ends. -/
theorem ncard_boundary (hi : Injective i) (hi' : Injective i') (hd : Disjoint (range i) (range i'))
    (hb : range i ∪ range i' = (modelWithCornersEuclideanQuadrant 1).boundary M)
    (hfin : Finite ((modelWithCornersEuclideanQuadrant 1).boundary M)) (P : M → Prop) :
    {x ∈ (modelWithCornersEuclideanQuadrant 1).boundary M | P x}.ncard =
      {x | P (i x)}.ncard + {x | P (i' x)}.ncard := by
  have hfin' : (range i ∪ range i').Finite := hb ▸ finite_coe_iff.1 hfin
  have : {x ∈ (modelWithCornersEuclideanQuadrant 1).boundary M | P x} =
      i '' {x | P (i x)} ∪ i' '' {x | P (i' x)} := by
    rw [← hb]
    ext x
    constructor
    · rintro ⟨⟨y, rfl⟩ | ⟨y, rfl⟩, hx⟩
      exacts [.inl ⟨y, hx, rfl⟩, .inr ⟨y, hx, rfl⟩]
    · rintro (⟨y, hx, rfl⟩ | ⟨y, hx, rfl⟩)
      exacts [⟨.inl ⟨y, rfl⟩, hx⟩, ⟨.inr ⟨y, rfl⟩, hx⟩]
  rw [this, ncard_union_eq (hd.mono (image_subset_range _ _) (image_subset_range _ _))
    (hfin'.subset ((image_subset_range _ _).trans subset_union_left))
    (hfin'.subset ((image_subset_range _ _).trans subset_union_right)),
    ncard_image_of_injective _ hi, ncard_image_of_injective _ hi']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {u : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))}

omit [T2Space M] [CompactSpace M] in
/-- The empty basis is positive at a point of an oriented face of dimension zero exactly when
outward vectors are. -/
theorem orientation_eq_iff {A : Set N} {j : N → M}
    {o : Manifold.Orientation (modelWithCornersEuclideanQuadrant 1) M}
    (h : IsOrientedFace I u A j o) {x : N} (hx : x ∈ A)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) :
    b.orientation = u x ↔ IsEnd o (j x) := by
  obtain ⟨-, hb, -, hd, h⟩ := h
  have hE : finrank ℝ E = 0 := by simpa using hd
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).unitsSMul fun _ => -1
  have hc : ∀ i, c i 0 < 0 := fun i => by
    simp [c, Basis.unitsSMul_apply, Subsingleton.elim 0 (Fin.cast finrank_euclideanSpace_fin i)]
  have hc' : c.orientation = -Manifold.Orientation.line :=
    (Orientation.eq_or_eq_neg _ _ (by simp)).resolve_left fun h' =>
      (hc _).not_gt ((Bordism.Corners.orientation_eq_line_iff c).1 h')
  have hj := (Bordism.Corners.isBoundaryPoint_iff_exists_eq_zero (j x)).1 (hb hx)
  refine (h x hx b c ((Bordism.Corners.isOutwardPointing_iff_quadrant _ _).2
    ⟨hj, fun i _ => Subsingleton.elim 0 i ▸ hc _⟩) fun i => (Fin.cast hE i).elim0).trans ?_
  exact ⟨fun h' => h'.symm.trans hc', fun h' => hc'.trans h'.symm⟩

/-- The point `x` of a manifold of dimension zero, with the orientation `u`, has the sign plus. -/
def IsPositive (u : ∀ x : N, _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E))) (x : N) :
    Prop :=
  ∀ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), b.orientation = u x

omit [T2Space M] [CompactSpace M] in
/-- A point of an oriented face of dimension zero is positive exactly when outward vectors are. -/
theorem isPositive_iff [FiniteDimensional ℝ E] {A : Set N} {j : N → M}
    {o : Manifold.Orientation (modelWithCornersEuclideanQuadrant 1) M}
    (h : IsOrientedFace I u A j o) {x : N} (hx : x ∈ A) : IsPositive u x ↔ IsEnd o (j x) :=
  ⟨fun h' => (orientation_eq_iff h hx _).1 (h' (finBasis ℝ E)), fun h' b =>
    (orientation_eq_iff h hx b).2 h'⟩

variable [FiniteDimensional ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N'] [ChartedSpace H' N']
  {u' : ∀ x : N', _root_.Orientation ℝ (TangentSpace I' x) (Fin (finrank ℝ E'))}

/-- **The signs of the boundary points of a cobordism.** If the boundary of a compact oriented
one-manifold is the disjoint union of `N` and of `N'` with the opposite orientation, then the signs
of the points of `N` and of the points of `N'` have the same sum. -/
theorem ncard_add_ncard (o : Manifold.Orientation (modelWithCornersEuclideanQuadrant 1) M)
    (hi : Injective i) (hi' : Injective i') (hd : Disjoint (range i) (range i'))
    (hb : range i ∪ range i' = (modelWithCornersEuclideanQuadrant 1).boundary M)
    (h : IsOrientedFace I u univ i o) (h' : IsOrientedFace I' (fun x => -u' x) univ i' o) :
    {x | IsPositive u x}.ncard + {x | ¬ IsPositive u' x}.ncard =
      {x | ¬ IsPositive u x}.ncard + {x | IsPositive u' x}.ncard := by
  have hE : finrank ℝ E' = 0 := by simpa using h'.2.2.2.1
  have hneg : ∀ x, IsPositive (fun x => -u' x) x ↔ ¬ IsPositive u' x := fun x => by
    refine ⟨fun h1 h2 => ?_, fun h1 b => ?_⟩
    · exact Module.Ray.ne_neg_self (u' x) ((h2 (finBasis ℝ E')).symm.trans (h1 (finBasis ℝ E')))
    · obtain ⟨b', hb'⟩ := not_forall.1 h1
      obtain rfl : b = b' := Basis.eq_of_apply_eq fun k => (Fin.cast hE k).elim0
      have : FiniteDimensional ℝ (TangentSpace I' x) := inferInstanceAs (FiniteDimensional ℝ E')
      exact (Orientation.eq_or_eq_neg _ _ (Fintype.card_fin _)).resolve_left hb'
  have key := ncard_boundary hi hi' hd hb (even_card_boundary o).1
  have h1 := ncard_eq_ncard o
  rw [key, key] at h1
  simpa only [← isPositive_iff h (mem_univ _), ← isPositive_iff h' (mem_univ _), hneg, not_not]
    using h1

end Cobordism

end ComplementaryLemmas.OneManifoldBoundary
