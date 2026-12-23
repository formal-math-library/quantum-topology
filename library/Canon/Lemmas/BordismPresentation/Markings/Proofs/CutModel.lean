/-
The pieces of a compact marked surface cut along curves, as images of typed surfaces.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation.Basic
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Collars
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Regions
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.StandardSmooth

/-!
# The pieces of a surface cut along curves

A piece of an e-surface of type `(g, n, 0)` cut along finitely many disjoint curves in the
interior is the image of the interior of a compact surface of some type `(h, m, 0)`, whose
boundary circles go onto the curves and boundary circles beside the piece.

## Main definitions

* `BordismPresentation.Markings.CutModel`: such a surface with its map.

## Main results

* `BordismPresentation.Markings.exists_cutModel`
-/

noncomputable section

open Set Topology Metric Function Surface
open scoped Manifold ContDiff

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A surface of type `(h, m, 0)` mapped onto the closure of the piece `W` cut off by the curves
of `C`: its boundary circles go injectively onto such curves and boundary circles, and the rest
bijectively onto `W`; a curve which two of them reach joins the piece to itself. -/
structure CutModel (I : ModelWithCorners ℝ E H) (C : Set (Set S)) (W : Set S) (K : Type)
    [TopologicalSpace K] where
  /-- The genus of the surface. -/
  genus : ℕ
  /-- The number of its boundary circles. -/
  holes : ℕ
  /-- The boundary circles. -/
  rim : Fin holes → Circle → K
  /-- The map onto the closure of the piece. -/
  toFun : K → S
  isOfType : IsOfType K genus holes 0
  continuous_rim : ∀ e, Continuous (rim e)
  injective_rim : ∀ e, Injective (rim e)
  disjoint_rim : Pairwise fun e e' => Disjoint (range (rim e)) (range (rim e'))
  not_isPlanarAt_rim : ∀ e z, ¬ IsPlanarAt (rim e z)
  exists_rim : ∀ x, ¬ IsPlanarAt x → ∃ e z, x = rim e z
  continuous : Continuous toFun
  injOn : InjOn toFun {x | IsPlanarAt x}
  image_eq : toFun '' {x | IsPlanarAt x} = W
  range_eq : range toFun = closure W
  injective_side : ∀ e, Injective (toFun ∘ rim e)
  side_mem : ∀ e, range (toFun ∘ rim e) ∈ C ∨ IsBoundaryCircle I (range (toFun ∘ rim e))
  isOpen_union : ∀ e e', e ≠ e' → range (toFun ∘ rim e) = range (toFun ∘ rim e') →
    IsOpen (W ∪ range (toFun ∘ rim e))

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ S] {C : Set (Set S)} {W : Set S}

/-- A piece of an e-surface of type `(g, n, 0)` cut along curves in the interior has a model. -/
theorem exists_cutModel (X : ESurface I S) {g n : ℕ} (hS : IsOfType S g n 0) (hC : C.Finite)
    (hCc : ∀ c ∈ C, IsSimpleClosedCurve c) (hCd : C.Pairwise Disjoint)
    (hCb : ∀ c ∈ C, Disjoint c (I.boundary S)) (hW : IsCutComponent I C W) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : T2Space K) (_ : CompactSpace K),
      Nonempty (CutModel I C W K) := by
  classical
  have := X.t2Space
  have := X.compactSpace
  obtain ⟨D, P, hD, hDd, hDP, hP, ⟨e⟩⟩ := id hS
  obtain rfl : P = ∅ := Finset.card_eq_zero.1 hP
  have hM : ∀ x : standard g, IsPlanarAt x := StandardModel.exists_chart g
  have hbd : ∀ x : S, x ∈ I.boundary S ↔
      (e x : standard g) ∈ ⋃ j, D j '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x => by
    rw [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two, mem_ofPred_eq,
      ← isPlanarAt_homeomorph_iff e, not_isPlanarAt_compl_discs_iff (M := ↥(standard g)) D _ hM
        (fun j => (hD j).continuous) (Finset.finite_toSet _)]
  -- the surface in the standard one
  set f : S → standard g := fun x => (e x : standard g) with hfdef
  have hfe : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hfr : range f = (⋃ j, D j '' ball 0 1)ᶜ := by
    rw [hfdef, ← comp_def, range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]
    simp
  have hfcl : IsClosedEmbedding f :=
    (Continuous.isClosedEmbedding hfe.continuous hfe.injective)
  have hballs : IsOpen (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isOpen_iUnion fun j => (hD j).isOpenMap _ isOpen_ball
  -- the curves and the boundary circles
  obtain ⟨N, ⟨F⟩⟩ := hC.to_subtype.exists_equiv_fin
  choose η hη hηr using fun k : Fin N => hCc _ (F.symm k).2
  let γ : Fin N ⊕ Fin n → Circle → standard g :=
    Sum.elim (fun k z => f (η k z)) fun i z => D i (circlePlane z)
  have hγc : ∀ i, Continuous (γ i) := by
    rintro (k | i)
    exacts [hfe.continuous.comp (hη k).continuous, (hD i).continuous.comp continuous_circlePlane]
  have hγi : ∀ i, Injective (γ i) := by
    rintro (k | i)
    exacts [hfe.injective.comp (hη k).injective, (hD i).injective.comp injective_circlePlane]
  have hsph : ∀ i (z : Circle), D i (circlePlane z) ∈ D i '' closedBall 0 1 := fun i z =>
    mem_image_of_mem _ (mem_closedBall_zero_iff.2 (norm_circlePlane z).le)
  have hk : ∀ k z, η k z ∈ ((F.symm k : C) : Set S) := fun k z =>
    (hηr k).subset (mem_range_self z)
  have hkint : ∀ k z, η k z ∉ I.boundary S := fun k z =>
    disjoint_left.1 (hCb _ (F.symm k).2) (hk k z)
  have hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := by
    rintro (k | i) (l | j) hne <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    · refine disjoint_left.1 (hCd (F.symm k).2 (F.symm l).2 ?_) (hk k z)
        (hfe.injective hw ▸ hk l w)
      exact fun h => hne (congrArg Sum.inl (F.symm.injective (Subtype.ext h)))
    · exact hkint k z ((hbd _).2 (mem_iUnion.2
        ⟨j, circlePlane w, mem_sphere_zero_iff_norm.2 (norm_circlePlane w), hw⟩))
    · exact hkint l w ((hbd _).2 (mem_iUnion.2
        ⟨i, circlePlane z, mem_sphere_zero_iff_norm.2 (norm_circlePlane z), hw.symm⟩))
    · exact disjoint_left.1 (hDd fun h => hne (congrArg Sum.inr h)) (hsph i z)
        ((show D j (circlePlane w) = D i (circlePlane z) from hw) ▸ hsph j w)
  have hY : ∀ y : standard g, ∃ c : OpenPartialHomeomorph (standard g) ℂ, y ∈ c.source :=
    fun y => by
    obtain ⟨c, hc⟩ := hM y
    refine ⟨c.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph, ?_⟩
    simpa using hc
  have : CompactSpace (standard g) := isCompact_iff_compactSpace.1 (isCompact_standard g)
  obtain ⟨κ, hκ, hκd, hκ0⟩ := exists_collars (standardOrientation g) finrank_euclideanSpace_fin
    hY hγc hγi hγd
  have hYo : Canon.IsOrientableManifold 2 (standard g) :=
    Canon.isOrientableManifold_of_manifoldOrientation (standardOrientation g).toOther
  -- the cut surface in the standard one
  set R := (⋃ i, range (γ i))ᶜ with hRdef
  have hmemR : ∀ x, f x ∈ R ↔ x ∈ (I.boundary S ∪ ⋃₀ C)ᶜ := by
    intro x
    simp only [hRdef, mem_compl_iff, not_iff_not, mem_iUnion, mem_range, Sum.exists, mem_union]
    constructor
    · rintro (⟨k, z, h⟩ | ⟨i, z, h⟩)
      · exact Or.inr ⟨_, (F.symm k).2, hfe.injective h ▸ hk k z⟩
      · exact Or.inl ((hbd x).2 (mem_iUnion.2
          ⟨i, circlePlane z, mem_sphere_zero_iff_norm.2 (norm_circlePlane z), h⟩))
    · rintro (h | ⟨c, hc, hxc⟩)
      · obtain ⟨i, v, hv, hvx⟩ := mem_iUnion.1 ((hbd x).1 h)
        rw [← range_circlePlane] at hv
        obtain ⟨z, rfl⟩ := hv
        exact Or.inr ⟨i, z, hvx⟩
      · obtain ⟨z, hz⟩ : x ∈ range (η (F ⟨c, hc⟩)) := by
          rw [hηr, F.symm_apply_apply]; exact hxc
        exact Or.inl ⟨_, z, congrArg f hz⟩
  obtain ⟨x₀, hx₀, rfl⟩ := hW
  set W := connectedComponentIn (I.boundary S ∪ ⋃₀ C)ᶜ x₀ with hWdef
  set V := connectedComponentIn R (f x₀) with hVdef
  have hVrange : V ⊆ range f := by
    have h1 : R ⊆ (⋃ j, D j '' ball 0 1) ∪
        (⋃ j, D j '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
      intro y hy
      refine or_iff_not_imp_left.2 fun hb hcb => hy ?_
      obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 hcb
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
      · exact (hb (mem_iUnion.2 ⟨j, v, mem_ball_zero_iff.2 h, rfl⟩)).elim
      · obtain ⟨z, hz⟩ : v ∈ range circlePlane := by
          rw [range_circlePlane]; exact mem_sphere_zero_iff_norm.2 h
        exact mem_iUnion.2 ⟨Sum.inr j, z, congrArg (D j) hz⟩
    have hmono : (⋃ j, D j '' ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ⊆
        ⋃ j, D j '' closedBall 0 1 := iUnion_mono fun j => image_mono ball_subset_closedBall
    refine fun y hy => hfr.symm.subset fun hyb => ?_
    have h2 := (isPreconnected_connectedComponentIn (F := R)
      (x := f x₀)).subset_left_of_subset_union
      (isClosed_iUnion_of_finite fun j =>
        ((isCompact_closedBall 0 1).image (hD j).continuous).isClosed).isOpen_compl hballs
      (disjoint_left.2 fun y hy hy' => hy (hmono hy'))
      ((connectedComponentIn_subset _ _).trans (h1.trans (union_comm _ _).subset))
      (⟨f x₀, mem_connectedComponentIn ((hmemR x₀).2 hx₀), fun hcb => ?_⟩ :
        (connectedComponentIn R (f x₀) ∩
          (⋃ j, D j '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ).Nonempty)
    · exact h2 hy (hmono hyb)
    · obtain ⟨j, v, hv, hvx⟩ := mem_iUnion.1 hcb
      rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with h | h
      · exact hfr.subset (mem_range_self x₀) (mem_iUnion.2 ⟨j, v, mem_ball_zero_iff.2 h, hvx⟩)
      · exact hx₀ (Or.inl ((hbd x₀).2
          (mem_iUnion.2 ⟨j, v, mem_sphere_zero_iff_norm.2 h, hvx⟩)))
  have hWV : f '' W = V := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · refine (isPreconnected_connectedComponentIn.image _ hfe.continuous.continuousOn)
        |>.subset_connectedComponentIn (mem_image_of_mem f (mem_connectedComponentIn hx₀)) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (hmemR x).2 (connectedComponentIn_subset _ _ hx)
    · obtain ⟨x, rfl⟩ := hVrange hy
      refine mem_image_of_mem f ?_
      have hpre : IsPreconnected (f ⁻¹' V) :=
        hfe.isInducing.isPreconnected_image.1 (by
          rw [image_preimage_eq_of_subset hVrange]
          exact isPreconnected_connectedComponentIn)
      exact hpre.subset_connectedComponentIn (mem_connectedComponentIn ((hmemR x₀).2 hx₀))
        (fun z hz => (hmemR z).1 (connectedComponentIn_subset R _ hz)) hy
  -- the model
  obtain ⟨T⟩ := nonempty_regionModel hκ hκd hY hYo hκ0
    (show f x₀ ∉ ⋃ i, range (γ i) from (hmemR x₀).2 hx₀)
  have hTf : ∀ x, T.toFun x ∈ range f := fun x => by
    refine closure_minimal hVrange hfcl.isClosed_range ?_
    exact T.range_eq.subset (mem_range_self x)
  choose q hq using hTf
  have hqc : Continuous q := hfe.continuous_iff.2 (by
    rw [show f ∘ q = T.toFun from funext hq]; exact T.continuous)
  have : CompactSpace T.carrier := isCompact_iff_compactSpace.1 T.isCompact
  have : Finite T.sides := Subtype.finite
  let σ := (Finite.equivFin T.sides).symm
  have hside : ∀ (d : T.sides) z, f (q (T.rim d z)) = γ d.1.1 z := fun d z => by
    rw [hq, T.apply_rim]
  have hrange : ∀ d : T.sides, f '' range (q ∘ T.rim d) = range (γ d.1.1) := fun d => by
    rw [← range_comp]
    exact congrArg range (funext (hside d))
  refine ⟨T.carrier, inferInstance, inferInstance, inferInstance, ⟨{
    genus := T.genus
    holes := Nat.card T.sides
    rim := fun k => T.rim (σ k)
    toFun := q
    isOfType := T.isOfType
    continuous_rim := fun k => T.continuous_rim _
    injective_rim := fun k => T.injective_rim _
    disjoint_rim := fun k l hkl => T.disjoint_rim (σ.injective.ne hkl)
    not_isPlanarAt_rim := fun k => T.not_isPlanarAt_rim _
    exists_rim := fun x hx => by
      obtain ⟨d, z, rfl⟩ := T.exists_rim x hx
      exact ⟨σ.symm d, z, by rw [σ.apply_symm_apply]⟩
    continuous := hqc
    injOn := fun x hx y hy h => T.injOn hx hy (by rw [← hq, ← hq, h])
    image_eq := ?_
    range_eq := ?_
    injective_side := fun k z w h => hγi (σ k).1.1
      (by rw [← hside, ← hside]; exact congrArg f h)
    side_mem := fun k => ?_
    isOpen_union := fun k l hkl h => ?_ }⟩⟩
  · apply hfe.injective.image_injective
    rw [← image_comp, show f ∘ q = T.toFun from funext hq, T.image_eq, hWV]
  · apply hfe.injective.image_injective
    rw [← range_comp, show f ∘ q = T.toFun from funext hq, T.range_eq, ← hfcl.closure_image_eq,
      hWV]
  · rcases hi : (σ k).1.1 with j | i
    · refine Or.inl ?_
      rw [show range (q ∘ T.rim (σ k)) = ((F.symm j : C) : Set S) from ?_]
      · exact (F.symm j).2
      · apply hfe.injective.image_injective
        rw [hrange, hi, ← hηr, ← range_comp]
        rfl
    · refine Or.inr ?_
      have hfi : f '' range (q ∘ T.rim (σ k)) = D i '' sphere 0 1 := by
        rw [hrange, hi, ← range_circlePlane, ← range_comp]
        rfl
      have hsub : range (q ∘ T.rim (σ k)) ⊆ I.boundary S := fun x hx =>
        (hbd x).2 (mem_iUnion.2 ⟨i, hfi.subset (mem_image_of_mem f hx)⟩)
      refine ⟨q (T.rim (σ k) 1), hsub (mem_range_self 1), Subset.antisymm
        ((isPreconnected_range (hqc.comp (T.continuous_rim _))).subset_connectedComponentIn
          (mem_range_self 1) hsub) fun x hx => ?_⟩
      have hcl : ∀ j, IsClosed (D j '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := fun j =>
        ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).image (hD j).continuous).isClosed
      by_contra hxr
      have hxi : f x ∉ D i '' sphere 0 1 := fun h =>
        hxr (hfe.injective.mem_set_image.1 (hfi.symm.subset h))
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((hbd x).1 (connectedComponentIn_subset _ _ hx))
      obtain ⟨y, -, hyi, hy⟩ := isPreconnected_closed_iff.1
        ((isPreconnected_connectedComponentIn (F := I.boundary S)
          (x := q (T.rim (σ k) 1))).image f hfe.continuous.continuousOn)
        (D i '' sphere 0 1) (⋃ j : {j // j ≠ i}, D j '' sphere 0 1) (hcl i)
        (isClosed_iUnion_of_finite fun j => hcl j)
        (by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨l, hl⟩ := mem_iUnion.1 ((hbd y).1 (connectedComponentIn_subset _ _ hy))
          rcases eq_or_ne l i with rfl | h
          · exact Or.inl hl
          · exact Or.inr (mem_iUnion.2 ⟨⟨l, h⟩, hl⟩))
        ⟨f (q (T.rim (σ k) 1)),
          mem_image_of_mem f (mem_connectedComponentIn (hsub (mem_range_self 1))),
          hfi.subset (mem_image_of_mem f (mem_range_self 1))⟩
        ⟨f x, mem_image_of_mem f hx,
          mem_iUnion.2 ⟨⟨j, by rintro rfl; exact hxi hj⟩, hj⟩⟩
      obtain ⟨⟨l, hli⟩, hl⟩ := mem_iUnion.1 hy
      exact disjoint_left.1
        ((hDd hli).mono (image_mono sphere_subset_closedBall) (image_mono sphere_subset_closedBall))
        hl hyi
  · have he : (σ k).1.1 = (σ l).1.1 := by_contra fun hne => by
      refine disjoint_left.1 (hγd hne) (mem_range_self 1) ?_
      rw [← hrange, ← h, hrange]
      exact mem_range_self 1
    have hb : ∀ b, ((σ k).1.1, b) ∈ T.sides := fun b => by
      have h2 : (σ k).1.2 ≠ (σ l).1.2 := fun e2 =>
        hkl (σ.injective (Subtype.ext (Prod.ext he e2)))
      have hl : ((σ k).1.1, (σ l).1.2) ∈ T.sides := by rw [he]; exact (σ l).2
      by_cases hb' : b = (σ k).1.2
      · subst hb'
        exact (σ k).2
      · obtain rfl : b = (σ l).1.2 := (Bool.eq_not.2 hb').trans (Bool.eq_not.2 h2.symm).symm
        exact hl
    have hpre : W ∪ range (q ∘ T.rim (σ k)) = f ⁻¹' (V ∪ range (γ (σ k).1.1)) := by
      rw [← hWV, ← hrange, ← image_union, preimage_image_eq _ hfe.injective]
    rw [hpre]
    exact (T.isOpen_union _ (hb true) (hb false)).preimage hfe.continuous

end BordismPresentation.Markings
