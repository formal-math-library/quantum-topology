/-
The seam of a piece gluing and its two outer halves.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Carried
import Canon.Lemmas.BordismPresentation.Signature.Wall.Halves
import Canon.Lemmas.AlgebraicTopology.ChainPush

/-!
# The seam of a piece gluing

The thickened halves of a piece gluing retract, over the edge of the piece, on the boundary of
either half outside the piece and, in their intersection, on the piece.  The intersection of both
with the boundary deforms into the edge, so each of its one-cycles has the periods of a cycle of
the edge.

## Main results

* `BordismB.IsPieceGluing.isCarriedBy_outside`, `isCarriedBy_seam`.
* `BordismB.IsPieceGluing.exists_cycle_edge`.
-/

open Set Function Module TopologicalSpace AlgebraicTopology Topology BordismB
open BordismPresentation.Signature
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- A real cochain which is a cocycle on a set containing a homotopy takes the same value on the
images of a cycle under the two ends of the homotopy. -/
theorem linearCombination_singularChainPush_eq_of_homotopy_real {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (H : C(unitInterval × X, Y)) {T : Set Y} (hH : ∀ p, H p ∈ T) {n : ℕ}
    {φ : singularCochain Y ℝ n} (hφ : IsVanishingOn (singularCoboundary ℝ Y ℝ n φ) T)
    {c : singularChain X n} (hc : singularChainBoundary X n c = 0) :
    Finsupp.linearCombination ℤ φ (singularChainPush n (homotopySlice H 1) c) =
      Finsupp.linearCombination ℤ φ (singularChainPush n (homotopySlice H 0) c) := by
  obtain ⟨r, hr, hr0, -⟩ := exists_singularChainBoundary_prismOperator H n c
  rw [hr0 hc, sub_zero] at hr
  rw [← sub_eq_zero, ← map_sub, ← hr, ← linearCombination_singularCoboundary_eq (R := ℝ)]
  exact hφ.linearCombination_eq_zero
    (prismOperator_mem_singularChainsIn H n (S := univ) (fun x _ t => hH (t, x))
      ((mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _))

/-- When a set deforms in two steps, inside itself, into the image of an embedded space, each of
its cycles has the periods of a cycle of that space. -/
theorem exists_cycle_of_deformation {X D : Type} [TopologicalSpace X] [TopologicalSpace D]
    {T : Set X} {η : C(D, X)} (hη : IsEmbedding η) (G G' : C(unitInterval × T, X))
    (hG : ∀ p, G p ∈ T) (hG' : ∀ p, G' p ∈ T) (h0 : ∀ y, G (0, y) = y)
    (h1 : ∀ y, G' (0, y) = G (1, y)) (hend : ∀ y, G' (1, y) ∈ range η) {n : ℕ}
    {c : singularChain X n} (hc : c ∈ singularChainsIn X T n)
    (hc0 : singularChainBoundary X n c = 0) :
    ∃ d : singularChain D n, singularChainBoundary D n d = 0 ∧
      ∀ φ : singularCochain X ℝ n, IsVanishingOn (singularCoboundary ℝ X ℝ n φ) T →
        Finsupp.linearCombination ℤ φ c = Finsupp.linearCombination ℤ φ
          (singularChainPush n η d) := by
  obtain ⟨e, rfl⟩ := hc
  let v := (ContinuousMap.id X).restrict T
  have he : singularChainBoundary _ n e = 0 := by
    refine singularChainPush_injective _ (f := v) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, map_zero]
    exact hc0
  obtain ⟨d, hd⟩ := exists_singularChainPush_eq_of_isEmbedding hη
    (singularChainPush_mem_singularChainsIn_of_forall n (homotopySlice G' 1) hend e)
  refine ⟨d, singularChainPush_injective _ (f := η) hη.injective ?_, fun φ hφ => ?_⟩
  · rw [← singularChainBoundary_singularChainPush, hd, singularChainBoundary_singularChainPush,
      he, map_zero, map_zero]
  show Finsupp.linearCombination ℤ φ (singularChainPush n v e) = _
  rw [hd, linearCombination_singularChainPush_eq_of_homotopy_real G' hG' hφ he,
    show homotopySlice G' 0 = homotopySlice G 1 from ContinuousMap.ext h1,
    linearCombination_singularChainPush_eq_of_homotopy_real G hG hφ he,
    show homotopySlice G 0 = v from ContinuousMap.ext h0]

end BordismPresentation.SignatureLayer

namespace BordismB.IsPieceGluing

open BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}
  {P' : Type} [TopologicalSpace P'] [ChartedSpace H P'] [IsManifold I ∞ P']
  {o' : Manifold.Orientation I P'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {q : Manifold.Orientation I Q}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {W : Bounding I P o} {Y : Bounding I P' o'} {Z : Bounding I Q q} {e : F → P} {e' : F → P'}
  {j : W.carrier → Z.carrier} {j' : Y.carrier → Z.carrier}
  {A B : Set Z.carrier} {h : C(unitInterval × A, A)} {h' : C(unitInterval × B, B)}

/-- The two halves agree on the piece. -/
theorem apply_collar_zero_eq
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j') (y : F) :
    j (W.collar (Manifold.halfLineMk 0, e y)) = j' (Y.collar (Manifold.halfLineMk 0, e' y)) :=
  (hj.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩

/-- **The thickened first half retracts on its boundary outside the piece**, over the edge. -/
theorem isCarriedBy_outside
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e)
    (hA : IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h)
    (hedge : MapsTo e (J.boundary F) (closure (range e)ᶜ))
    (η : C(↥(J.boundary F), Z.carrier))
    (hη₀ : ∀ y : ↥(J.boundary F), η y = j (W.collar (Manifold.halfLineMk 0, e y))) :
    IsCarriedBy (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A) η
      ⟨hedge.restrict, he.1.continuous.restrict hedge⟩ := by
  have := W.compactSpace_boundary
  set S := ((𝓡∂ 1).prod I).boundary Z.carrier with hS
  have hfr : e '' J.boundary F ⊆ frontier (range e) := (he.frontier_range W).ge
  have hC : IsClosed (closure (range e)ᶜ) := isClosed_closure
  have : CompactSpace ↥(closure (range e)ᶜ) := isCompact_iff_compactSpace.1 hC.isCompact
  let k : C(↥(closure (range e)ᶜ), Z.carrier) :=
    ⟨fun x => j (W.collar (Manifold.halfLineMk 0, x.1)), hj.1.1.comp
      (W.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk continuous_subtype_val))⟩
  have hk : IsClosedEmbedding k := k.continuous.isClosedEmbedding fun x y hxy =>
    Subtype.ext (congrArg Prod.snd (W.injective_collar (hj.2.1.1 hxy)))
  have hkr : range k = range j ∩ S := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨mem_range_self _, (hj.mem_boundary_left_iff hfr _).2 ⟨(_, x.1), ⟨rfl, x.2⟩, rfl⟩⟩
    · rintro ⟨⟨a, rfl⟩, ha⟩
      obtain ⟨⟨t, x⟩, ⟨rfl, hx⟩, rfl⟩ := (hj.mem_boundary_left_iff hfr a).1 ha
      exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨⟨k, fun x => ⟨(hkr.le (mem_range_self x)).2, hA.subset (mem_range_self _)⟩,
    ContinuousMap.ext fun y => (hη₀ y).symm⟩,
    ⟨fun z => hk.isEmbedding.toHomeomorph.symm ⟨h (1, ⟨z.1, z.2.2⟩),
      hkr.ge ⟨hA.apply_one_mem _, hA.keep' 1 _ z.2.1⟩⟩,
      hk.isEmbedding.toHomeomorph.symm.continuous.comp
        ((continuous_subtype_val.comp (h.continuous.comp (continuous_const.prodMk
          (continuous_subtype_val.subtype_mk _)))).subtype_mk _)⟩, fun y hy => ?_⟩
  refine (Homeomorph.symm_apply_eq _).2 (Subtype.ext ?_)
  show (h (1, ⟨η y, hy.2⟩) : Z.carrier) = k _
  rw [hA.fixed 1 _ ⟨_, (hη₀ y).symm⟩]
  exact hη₀ y

/-- **The seam retracts on the piece**, over the edge. -/
theorem isCarriedBy_seam
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e)
    (hA : IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h)
    (hB : IsThickening (range j') (range j) (((𝓡∂ 1).prod I).boundary Z.carrier) B h')
    (η : C(↥(J.boundary F), Z.carrier))
    (hη₀ : ∀ y : ↥(J.boundary F), η y = j (W.collar (Manifold.halfLineMk 0, e y))) :
    IsCarriedBy (A ∩ B) η ((ContinuousMap.id F).restrict (J.boundary F)) := by
  have := W.compactSpace_boundary
  have : T2Space P := (W.isOpenEmbedding_collar.isEmbedding.comp
    (isEmbedding_prodMkRight (X := EuclideanHalfSpace 1) (Manifold.halfLineMk 0))).t2Space
  have : CompactSpace F := he.1.compactSpace
  let θ : C(F, Z.carrier) :=
    ⟨fun y => j (W.collar (Manifold.halfLineMk 0, e y)), hj.1.1.comp
      (W.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk he.1.continuous))⟩
  have hθ : IsClosedEmbedding θ := θ.continuous.isClosedEmbedding fun a b hab =>
    he.1.injective (congrArg Prod.snd (W.injective_collar (hj.2.1.1 hab)))
  have hθr : range θ = range j ∩ range j' := hj.range_inter_range.symm
  have hθm : ∀ y, θ y ∈ range j ∩ range j' := fun y => hθr.le (mem_range_self y)
  have hhB : ∀ w : ↥(A ∩ B), (h (1, ⟨w.1, w.2.1⟩) : Z.carrier) ∈ B := fun w => by
    rcases hj.2.2.1.1.ge (mem_univ w.1) with hw | hw
    · rw [hA.fixed 1 ⟨w.1, w.2.1⟩ hw]
      exact w.2.2
    · exact hB.subset (hA.keep 1 ⟨w.1, w.2.1⟩ hw)
  refine ⟨⟨θ, fun y => ⟨hA.subset (hθm y).1, hB.subset (hθm y).2⟩,
    ContinuousMap.ext fun y => (hη₀ y).symm⟩,
    ⟨fun w => hθ.isEmbedding.toHomeomorph.symm
      ⟨h' (1, ⟨h (1, ⟨w.1, w.2.1⟩), hhB w⟩),
        hθr.ge ⟨hB.keep 1 _ (hA.apply_one_mem _), hB.apply_one_mem _⟩⟩,
      hθ.isEmbedding.toHomeomorph.symm.continuous.comp ((continuous_subtype_val.comp
        (h'.continuous.comp (continuous_const.prodMk ((continuous_subtype_val.comp
          (h.continuous.comp (continuous_const.prodMk
            (continuous_subtype_val.subtype_mk _)))).subtype_mk _)))).subtype_mk _)⟩,
    fun y hy => (Homeomorph.symm_apply_eq _).2 (Subtype.ext ?_)⟩
  show (h' (1, ⟨h (1, ⟨η y, hy.1⟩), hhB ⟨η y, hy⟩⟩) : Z.carrier) = θ y.1
  have hm : η y ∈ range j ∩ range j' := (hη₀ y).symm ▸ hθm y.1
  have e₁ := hA.fixed 1 ⟨η y, hy.1⟩ hm.1
  simp only [e₁]
  rw [hB.fixed 1 _ hm.2]
  exact hη₀ y

/-- **The cycles of the seam in the boundary have the periods of cycles of the edge.** -/
theorem exists_cycle_edge
    (hj : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id e) (Y.collar ∘ Prod.map id e')
      W.orientation Y.orientation Z.orientation j j')
    (he : IsRetractiblePiece J I e)
    (hA : IsThickening (range j) (range j') (((𝓡∂ 1).prod I).boundary Z.carrier) A h)
    (hB : IsThickening (range j') (range j) (((𝓡∂ 1).prod I).boundary Z.carrier) B h')
    (η : C(↥(J.boundary F), Z.carrier))
    (hη₀ : ∀ y : ↥(J.boundary F), η y = j (W.collar (Manifold.halfLineMk 0, e y))) {n : ℕ}
    {c : singularChain Z.carrier n}
    (hc : c ∈ singularChainsIn Z.carrier (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A ∩ B) n)
    (hc0 : singularChainBoundary Z.carrier n c = 0) :
    ∃ d : singularChain ↥(J.boundary F) n, singularChainBoundary _ n d = 0 ∧
      ∀ φ : singularCochain Z.carrier ℝ n,
        IsVanishingOn (singularCoboundary ℝ Z.carrier ℝ n φ)
            (((𝓡∂ 1).prod I).boundary Z.carrier ∩ A ∩ B) →
          Finsupp.linearCombination ℤ φ c = Finsupp.linearCombination ℤ φ
            (singularChainPush n η d) := by
  set S := ((𝓡∂ 1).prod I).boundary Z.carrier with hS
  have hfr : e '' J.boundary F ⊆ frontier (range e) := (he.frontier_range W).ge
  let θ : C(F, Z.carrier) :=
    ⟨fun y => j (W.collar (Manifold.halfLineMk 0, e y)), hj.1.1.comp
      (W.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk he.1.continuous))⟩
  obtain rfl : η = θ.comp ((ContinuousMap.id F).restrict (J.boundary F)) :=
    ContinuousMap.ext hη₀
  have hθr : range θ = range j ∩ range j' := hj.range_inter_range.symm
  have := W.compactSpace_boundary
  have : T2Space P := (W.isOpenEmbedding_collar.isEmbedding.comp
    (isEmbedding_prodMkRight (X := EuclideanHalfSpace 1) (Manifold.halfLineMk 0))).t2Space
  have : CompactSpace F := he.1.compactSpace
  have hθ : IsClosedEmbedding θ := θ.continuous.isClosedEmbedding fun a b hab =>
    he.1.injective (congrArg Prod.snd (W.injective_collar (hj.2.1.1 hab)))
  let toA : C(↥(S ∩ A ∩ B), A) :=
    ⟨fun z => ⟨z.1, z.2.1.2⟩, continuous_subtype_val.subtype_mk _⟩
  let G : C(unitInterval × ↥(S ∩ A ∩ B), Z.carrier) :=
    ⟨fun p => h (p.1, toA p.2), continuous_subtype_val.comp
      (h.continuous.comp (continuous_fst.prodMk (toA.continuous.comp continuous_snd)))⟩
  have hG : ∀ p, G p ∈ S ∩ A ∩ B := by
    rintro ⟨t, z⟩
    refine ⟨⟨hA.keep' t _ z.2.1.1, (h (t, toA z)).2⟩, ?_⟩
    rcases hj.2.2.1.1.ge (mem_univ z.1) with hz | hz
    · show (h (t, toA z) : Z.carrier) ∈ B
      rw [hA.fixed t _ hz]
      exact z.2.2
    · exact hB.subset (hA.keep t _ hz)
  let G' : C(unitInterval × ↥(S ∩ A ∩ B), Z.carrier) :=
    ⟨fun p => h' (p.1, ⟨h (1, toA p.2), (hG (1, p.2)).2⟩), continuous_subtype_val.comp
      (h'.continuous.comp (continuous_fst.prodMk ((continuous_subtype_val.comp (h.continuous.comp
        (continuous_const.prodMk (toA.continuous.comp continuous_snd)))).subtype_mk _)))⟩
  have hG'j : ∀ p, G' p ∈ range j := fun p => hB.keep p.1 _ (hA.apply_one_mem _)
  refine exists_cycle_of_deformation
    (η := θ.comp ((ContinuousMap.id F).restrict (J.boundary F)))
    (hθ.isEmbedding.comp (IsEmbedding.subtypeVal (p := fun y => y ∈ J.boundary F))) G G' hG
    (fun p => ⟨⟨hB.keep' p.1 _ (hG (1, p.2)).1.1, hA.subset (hG'j p)⟩, (h' _).2⟩)
    (fun z => congrArg Subtype.val (hA.apply_zero _))
    (fun z => congrArg Subtype.val (hB.apply_zero _)) (fun z => ?_) hc hc0
  obtain ⟨y, hy⟩ := hθr.ge ⟨hG'j (1, z), hB.apply_one_mem _⟩
  obtain ⟨⟨t, x⟩, ⟨-, hx⟩, hp⟩ := (hj.mem_boundary_left_iff hfr _).1
    (hy.symm ▸ hB.keep' 1 _ (hG (1, z)).1.1 : θ y ∈ S)
  obtain rfl : x = e y := congrArg Prod.snd (W.injective_collar hp)
  exact ⟨⟨y, he.2.1.le (Or.inl hx)⟩, hy⟩

end BordismB.IsPieceGluing
