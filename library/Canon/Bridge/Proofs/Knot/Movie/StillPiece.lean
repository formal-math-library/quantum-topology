import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Knot.LinkSameImage
import Mathlib.Topology.Separation.Connected

/-!
# Isotopies of the plane that rest outside a disc

Where the slices of a stretch rest outside a disc and have over it only points with one height
over each place, the crossings stay at their places and a component outside the disc keeps its
points. So the relabelling of an isotopy of the plane along the stretch is the one by places.

## Main results

* `Canon.LinkDiagram.Drawing.crossingPoint_mem_range_of_outside`.
* `Canon.LinkCobordism.IsPlanarIsotopyPiece.crossingPoint_eq_of_rest`,
  `Canon.LinkCobordism.IsPlanarIsotopyPiece.range_freeCircle_eq_of_rest`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

namespace Link

variable {L L' : Link}

/-- Where the points of `L` are those of `L'` and points of a closed set apart from `L'`, a
component of `L` with a point of one of `L'` has its points. -/
theorem range_curve_eq_of_apart {A : Set (EuclideanSpace ℝ (Fin 3))} (hA : IsClosed A)
    (hdisj : ∀ x ∈ L'.image, x ∉ A) (hsub : L'.image ⊆ L.image) (hsup : L.image ⊆ L'.image ∪ A)
    {i : Fin L.numComponents} {j : Fin L'.numComponents} {s t : ℝ}
    (hst : L.curve i s = L'.curve j t) : range (L.curve i) = range (L'.curve j) := by
  obtain ⟨i', hi'⟩ := exists_range_subset_of_image_subset hsub j
  obtain ⟨v, hv⟩ := hi' ⟨t, rfl⟩
  obtain rfl : i' = i := (L.eq_imp _ _ _ _ (hv.trans hst.symm)).1
  refine subset_antisymm ?_ hi'
  have hclosed : IsClosed L'.image := isClosed_iUnion_of_finite fun m => by
    rw [← (L'.periodic m).image_Icc one_pos 0]
    exact (isCompact_Icc.image (L'.smooth m).continuous).isClosed
  have hpre := isPreconnected_range (L.smooth i').continuous
  have hall : range (L.curve i') ⊆ L'.image ∪ A := fun y hy => hsup (mem_iUnion.2 ⟨i', hy⟩)
  have hin : range (L.curve i') ⊆ L'.image := fun y hy => (hall hy).resolve_right fun hyA => by
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hpre _ _ hclosed hA hall
      ⟨_, mem_range_self s, hst ▸ mem_iUnion.2 ⟨j, t, rfl⟩⟩ ⟨y, hy, hyA⟩
    exact hdisj z hz hz'
  obtain ⟨j', hj'⟩ := L'.exists_subset_range hpre (range_nonempty _) hin
  obtain ⟨u, hu⟩ := hj' ⟨s, rfl⟩
  obtain rfl : j' = j := (L'.eq_imp _ _ _ _ (hu.trans hst)).1
  exact hj'

end Link

variable {K L' : Link} {E D : LinkDiagram} {c : ℝ × ℝ} {r : ℝ}

namespace LinkDiagram.Drawing

/-- Where a link has over a region one height over each place and outside it only points of a link
`K`, its crossings are drawn off the region at crossings of `K`. -/
theorem crossingPoint_mem_range_of_outside {A : Set (ℝ × ℝ)} (V : D.Drawing K) (W : E.Drawing L')
    (hout : ∀ x ∈ L'.image, (x 0, x 1) ∉ A → x ∈ K.image)
    (hinj : ∀ x ∈ L'.image, ∀ y ∈ L'.image, (x 0, x 1) ∈ A →
      (x 0, x 1) = (y 0, y 1) → x = y) (k : Fin E.numCrossings) :
    W.crossingPoint k ∉ A ∧ W.crossingPoint k ∈ range V.crossingPoint := by
  set p := W.strand (k, true)
  set q := W.strand (k, false)
  have hmeet : L'.shadow p.1 p.2 = L'.shadow q.1 q.2 := W.meets k
  have hne : L'.curve p.1 p.2 ≠ L'.curve q.1 q.2 := fun e => by
    have := W.higher k
    rw [show L'.curve (W.strand (k, true)).1 (W.strand (k, true)).2 =
      L'.curve (W.strand (k, false)).1 (W.strand (k, false)).2 from e] at this
    exact lt_irrefl _ this
  have hp : L'.curve p.1 p.2 ∈ L'.image := mem_iUnion.2 ⟨p.1, p.2, rfl⟩
  have hq : L'.curve q.1 q.2 ∈ L'.image := mem_iUnion.2 ⟨q.1, q.2, rfl⟩
  have hnot : L'.shadow p.1 p.2 ∉ A := fun hin => hne (hinj _ hp _ hq hin hmeet)
  refine ⟨hnot, ?_⟩
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hout _ hp hnot)
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 (hout _ hq (hmeet ▸ hnot :))
  -- the parameters reduced to the period
  have hred : ∀ (i : Fin K.numComponents) (s : ℝ),
      K.curve i (Int.fract s) = K.curve i s := fun i s => by
    conv_rhs => rw [← Int.fract_add_floor s]
    have := (K.periodic i).int_mul ⌊s⌋ (Int.fract s)
    rw [mul_one] at this
    exact this.symm
  have hdp : K.IsDoublePoint (i, Int.fract s) := by
    refine ⟨(j, Int.fract u), ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, fun ⟨hji, m, hm⟩ => hne ?_,
      ?_⟩
    · rw [← hs, ← hu, ← hred i s, ← hred j u]
      simp only at hji hm
      rw [hji, hm]
      simpa using (K.periodic i).int_mul m (Int.fract u)
    · simp only [Link.shadow, hred, hs, hu]
      exact hmeet.symm
  obtain ⟨⟨k', b⟩, hk'⟩ := (V.mem_range _).2 ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, hdp⟩
  refine ⟨k', ?_⟩
  have hat : K.shadow (V.strand (k', b)).1 (V.strand (k', b)).2 = W.crossingPoint k := by
    rw [hk']
    simp only [crossingPoint, Link.shadow, hred, hs]
    rfl
  cases b
  · exact (V.meets k').trans hat
  · exact hat

end LinkDiagram.Drawing

namespace LinkCobordism

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {a b : ℝ} {D' : LinkDiagram}

/-- Along an isotopy of the plane that rests outside a disc the crossings stay at their places. -/
theorem IsPlanarIsotopyPiece.crossingPoint_eq_of_rest {V : E.Drawing L} {V' : D'.Drawing L'}
    {M : E.Relabelling D'} (h : T.IsPlanarIsotopyPiece a b V V' M) (V₀ : D.Drawing K)
    (hout : ∀ τ ∈ Icc a b, ∀ x, (x, τ) ∈ T.carrier → (x 0, x 1) ∉ roundDisc c r → x ∈ K.image)
    (hinj : ∀ τ ∈ Icc a b, ∀ x y, (x, τ) ∈ T.carrier → (y, τ) ∈ T.carrier →
      (x 0, x 1) ∈ roundDisc c r → (x 0, x 1) = (y 0, y 1) → x = y) (k : Fin E.numCrossings) :
    V'.crossingPoint (M.crossing k) = V.crossingPoint k := by
  obtain ⟨γ, W, hW, -⟩ := h
  obtain ⟨hc, hca, hcb⟩ := hW k
  have hmem : ∀ τ ∈ Icc a b, (W τ).crossingPoint k ∈ range V₀.crossingPoint := fun τ hτ =>
    (V₀.crossingPoint_mem_range_of_outside (W τ)
      (fun x hx => hout τ hτ x ((γ.isSliceAt τ hτ).1.superset hx))
      (fun x hx y hy => hinj τ hτ x y ((γ.isSliceAt τ hτ).1.superset hx)
        ((γ.isSliceAt τ hτ).1.superset hy)) k).2
  rw [← hca, ← hcb]
  exact (not_nontrivial_iff.1 fun hn => (isPreconnected_Icc.image _ hc).infinite_of_nontrivial hn
    ((finite_range _).subset (image_subset_iff.2 hmem)))
    (mem_image_of_mem _ (right_mem_Icc.2 γ.le)) (mem_image_of_mem _ (left_mem_Icc.2 γ.le))

/-- Along an isotopy of the plane that rests outside a disc a free circle outside the disc keeps
its points. -/
theorem IsPlanarIsotopyPiece.range_freeCircle_eq_of_rest {V : E.Drawing L} {V' : D'.Drawing L'}
    {M : E.Relabelling D'} (h : T.IsPlanarIsotopyPiece a b V V' M)
    (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hmiss : ∀ x ∈ K.image, (x 0, x 1) ∉ roundDisc c r)
    (hrest : ∀ τ ∈ Icc a b, ∀ x, (x 0, x 1) ∉ roundDisc c r →
      ((x, τ) ∈ T.carrier ↔ x ∈ K.image))
    {k : Fin E.numFreeCircles} (hk : (∃ s, L.shadow (V.freeCircle k).1 s ∉ roundDisc c r) ∨
      ∃ s, L'.shadow (V'.freeCircle (M.circle k)).1 s ∉ roundDisc c r) :
    range (L'.curve (V'.freeCircle (M.circle k)).1) = range (L.curve (V.freeCircle k).1) := by
  obtain ⟨γ, W, -, hW⟩ := h
  obtain ⟨hcomp, hfin⟩ := hW k
  set i := (V.freeCircle k).1
  set F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => (γ.link p.1).curve (γ.component p.1 i) p.2
  have hF : ContinuousOn F (Icc a b ×ˢ univ) := γ.continuousOn i
  have hKclosed : IsClosed K.image := isClosed_iUnion_of_finite fun m => by
    rw [← (K.periodic m).image_Icc one_pos 0]
    exact (isCompact_Icc.image (K.smooth m).continuous).isClosed
  have hdisc : IsClosed {x : EuclideanSpace ℝ (Fin 3) | (x 0, x 1) ∈ roundDisc c r} :=
    (isClosed_le (by fun_prop) continuous_const).preimage (by fun_prop)
  have hpre : IsPreconnected (F '' (Icc a b ×ˢ univ)) :=
    (isPreconnected_Icc.prod isPreconnected_univ).image F hF
  have hsub : F '' (Icc a b ×ˢ univ) ⊆ K.image ∪ {x | (x 0, x 1) ∈ roundDisc c r} := by
    rintro _ ⟨⟨τ, s⟩, ⟨hτ, -⟩, rfl⟩
    by_cases hd : (F (τ, s) 0, F (τ, s) 1) ∈ roundDisc c r
    · exact Or.inr hd
    · exact Or.inl ((hrest τ hτ _ hd).1
        ((γ.isSliceAt τ hτ).1.superset (mem_iUnion.2 ⟨_, s, rfl⟩)))
  have hK : F '' (Icc a b ×ˢ univ) ⊆ K.image := by
    obtain ⟨q, hq, hin⟩ : ∃ q ∈ Icc a b ×ˢ (univ : Set ℝ), F q ∈ K.image := by
      rcases hk with ⟨s, hs⟩ | ⟨s, hs⟩
      · refine ⟨(a, s), ⟨left_mem_Icc.2 γ.le, mem_univ s⟩, ?_⟩
        rw [show F (a, s) = L.curve i s from γ.start_eq i s]
        exact (hrest a (left_mem_Icc.2 γ.le) _ hs).1 (hL.1.superset (mem_iUnion.2 ⟨i, s, rfl⟩))
      · obtain ⟨φ, hφ⟩ := γ.final_eq i
        refine ⟨(b, 0), ⟨right_mem_Icc.2 γ.le, mem_univ _⟩, ?_⟩
        rw [show F (b, 0) = L'.curve (γ.final i) (φ.toFun 0) from (hφ 0).symm]
        have hj : range (L'.curve (γ.final i)) ⊆
            K.image ∪ {x | (x 0, x 1) ∈ roundDisc c r} := fun y hy => by
          by_cases hd : (y 0, y 1) ∈ roundDisc c r
          · exact Or.inr hd
          · exact Or.inl ((hrest b (right_mem_Icc.2 γ.le) y hd).1
              (hL'.1.superset (mem_iUnion.2 ⟨_, hy⟩)))
        refine (hj (mem_range_self _)).resolve_right fun hyd => ?_
        obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1
          (isPreconnected_range (L'.smooth _).continuous) _ _ hKclosed hdisc hj
          ⟨_, mem_range_self s, (hrest b (right_mem_Icc.2 γ.le) _ (hfin ▸ hs :)).1
            (hL'.1.superset (mem_iUnion.2 ⟨_, s, rfl⟩))⟩ ⟨_, mem_range_self _, hyd⟩
        exact hmiss z hz hz'
    refine fun y hy => (hsub hy).resolve_right fun hyd => ?_
    obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hpre _ _ hKclosed hdisc hsub
      ⟨_, ⟨q, hq, rfl⟩, hin⟩ ⟨y, hy, hyd⟩
    exact hmiss z hz hz'
  obtain ⟨m, hm⟩ := K.exists_subset_range hpre
    ⟨_, ⟨(a, 0), ⟨left_mem_Icc.2 γ.le, mem_univ _⟩, rfl⟩⟩ hK
  -- at each time of the stretch the component has the points of that component of `K`
  have key : ∀ (M' : Link) (τ : ℝ), τ ∈ Icc a b → T.IsSliceAt τ M' →
      ∀ (j : Fin M'.numComponents) (s : ℝ), M'.curve j s ∈ range (K.curve m) →
        range (M'.curve j) = range (K.curve m) := by
    rintro M' τ hτ hM' j s ⟨u, hu⟩
    refine Link.range_curve_eq_of_apart hdisc (fun x hx => hmiss x hx)
      (fun x hx => hM'.1.subset ((hrest τ hτ x (hmiss x hx)).2 hx)) (fun x hx => ?_) hu.symm
    by_cases hd : (x 0, x 1) ∈ roundDisc c r
    · exact Or.inr hd
    · exact Or.inl ((hrest τ hτ x hd).1 (hM'.1.superset hx))
  have hstart : range (L.curve i) = range (K.curve m) :=
    key L a (left_mem_Icc.2 γ.le) hL i 0
      (γ.start_eq i 0 ▸ hm ⟨(a, 0), ⟨left_mem_Icc.2 γ.le, mem_univ _⟩, rfl⟩)
  obtain ⟨φ, hφ⟩ := γ.final_eq i
  have hend : range (L'.curve (γ.final i)) = range (K.curve m) :=
    key L' b (right_mem_Icc.2 γ.le) hL' (γ.final i) (φ.toFun 0)
      ((hφ 0).symm ▸ hm ⟨(b, 0), ⟨right_mem_Icc.2 γ.le, mem_univ _⟩, rfl⟩)
  rw [show ((V'.freeCircle (M.circle k)).1) = γ.final i from hfin, hstart, hend]

end LinkCobordism

end Canon
