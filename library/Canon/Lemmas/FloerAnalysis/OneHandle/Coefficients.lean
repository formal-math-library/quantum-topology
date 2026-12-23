/-
The generators and the differential of the diagram of a one-handle.
-/
import Canon.Lemmas.FloerAnalysis.OneHandle.MappedDisc
import Canon.Lemmas.FloerAnalysis.OneHandle.Split

/-!
# The differential of the diagram of a one-handle

The generators of the connected sum with `S¹ × S²` are the old generators with the top or with
the bottom added.  For a split path, with counted discs finite in number, the differential
between two tops and between two bottoms has the old coefficients and the others vanish, as the
two bigons of the summand cancel modulo two.

## Main definitions

* `FloerAnalysis.OneHandle.oneHandleGenerator`: the generators.

## Main results

* `FloerAnalysis.OneHandle.hatDifferential_top_top`, `hatDifferential_bottom_bottom`,
  `hatDifferential_top_bottom`, `hatDifferential_bottom_top`: the coefficients.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.OneHandle

open Stab

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

include hc hdis in
/-- The old generators with a crossing of the summand lie in the product piece. -/
theorem mem_piece_generator {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.lower)) {p : ModelSurface c}
    (hp : p ∈ ({summandTop c, summandBottom c} : Set (ModelSurface c))) :
    (x, p) ∈ piece D.d (oldPiece c) (torusBand c) :=
  mem_piece_of_mem_torus (mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)).1 hx
    (summandCore_subset_torusBand c hc
      ((summandCircles_subset c).1 ((summand_inter c hc).ge hp).1))

/-- The generators of the diagram of the one-handle. -/
theorem torus_inter_oneHandle :
    torus (range ∘ (oneHandleDiagram D c hc hdis).lower) ∩
        torus (range ∘ (oneHandleDiagram D c hc hdis).upper) =
      gluePoint (oldPiece c) '' ((torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) ×ˢ
        {summandTop c, summandBottom c}) := by
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  show torus (fun i => range (modelCircles D c D.lower torusLower i)) ∩
    torus (fun i => range (modelCircles D c D.upper handleUpper i)) = _
  rw [torus_modelCircles, torus_modelCircles, ← summand_inter c hc]
  exact torus_cons_inter_prod (disjoint_oldPiece_torusBand c) hls hus
    ((summandCircles_subset c).1.trans (summandCore_subset_torusBand c hc))
    ((summandCircles_subset c).2.trans (summandCore_subset_torusBand c hc))

/-- The point added to a generator: the top on the first summand, the bottom on the second. -/
def addedCrossing (c : BoundaryCoordinates D.Surface 1) : D.Generator ⊕ D.Generator → ModelSurface c :=
  Sum.elim (fun _ => summandTop c) fun _ => summandBottom c

/-- The old part of a generator. -/
def oldPart : D.Generator ⊕ D.Generator → D.Generator :=
  Sum.elim id id

variable (hc hdis) in
/-- **The generators**: the old ones with the top and the old ones with the bottom. -/
def oneHandleGenerator : D.Generator ⊕ D.Generator ≃ (oneHandleDiagram D c hc hdis).Generator :=
  Equiv.ofBijective
    (fun z => ⟨gluePoint (oldPiece c)
        ((oldPart z : SymmetricProductSpace D.Surface D.d), addedCrossing c z), by
      show _ ∈ torus (range ∘ (oneHandleDiagram D c hc hdis).lower) ∩
        torus (range ∘ (oneHandleDiagram D c hc hdis).upper)
      rw [torus_inter_oneHandle]
      refine mem_image_of_mem _ ⟨(oldPart z).2, ?_⟩
      rcases z with z | z
      exacts [mem_insert _ _, mem_insert_of_mem _ rfl]⟩)
    ⟨fun z z' h => by
      have hmem : ∀ z : D.Generator ⊕ D.Generator,
          ((oldPart z : SymmetricProductSpace D.Surface D.d), addedCrossing c z) ∈
            piece D.d (oldPiece c) (torusBand c) := fun z =>
        mem_piece_generator (hc := hc) (hdis := hdis) (oldPart z).2.1 (by
          rcases z with z | z
          exacts [mem_insert _ _, mem_insert_of_mem _ rfl])
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸
        injOn_gluePoint (disjoint_oldPiece_torusBand c) (hmem z) (hmem z') (congrArg Subtype.val h)
      have hne := summandTop_ne_summandBottom c hc
      rcases z with z | z <;> rcases z' with z' | z'
      exacts [congrArg Sum.inl (Subtype.ext h1), absurd h2 hne, absurd h2.symm hne,
        congrArg Sum.inr (Subtype.ext h1)],
    fun g => by
      obtain ⟨⟨x, p⟩, ⟨hx, hp⟩, he⟩ := torus_inter_oneHandle.le g.2
      rcases hp with rfl | rfl
      exacts [⟨Sum.inl ⟨x, hx⟩, Subtype.ext he⟩, ⟨Sum.inr ⟨x, hx⟩, Subtype.ext he⟩]⟩

variable {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace (ModelSurface c) (D.d + 1),
    TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) x}
  (h : IsTwoPointPair (oldPiece c) (torusBand c) (range (newMap c ∘ torusLower))
    (range (newMap c ∘ handleUpper)) (summandCore c) (summandTop c) (summandBottom c)
    (range ∘ D.lower) (range ∘ D.upper) D.w J
    (range ∘ (oneHandleDiagram D c hc hdis).lower)
    (range ∘ (oneHandleDiagram D c hc hdis).upper) (oneHandleDiagram D c hc hdis).w J')

include h

/-- The diagonal coefficient at one of the two crossings. -/
theorem hatDifferential_gluePoint {p : ModelSurface c}
    (hp : p ∈ range (newMap c ∘ torusLower) ∩ range (newMap c ∘ handleUpper))
    (x y : D.Generator) (x' y' : (oneHandleDiagram D c hc hdis).Generator)
    (hx' : x'.1 = gluePoint (oldPiece c) ((x : SymmetricProductSpace D.Surface D.d), p))
    (hy' : y'.1 = gluePoint (oldPiece c) ((y : SymmetricProductSpace D.Surface D.d), p))
    (hfin : Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y //
          IsCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ},
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ.1)) :
    (oneHandleDiagram D c hc hdis).hatDifferential J' (Finsupp.single x' 1) y' =
      D.hatDifferential J (Finsupp.single x 1) y := by
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  have : Finite ↥((torus (range ∘ (oneHandleDiagram D c hc hdis).lower :
        Fin (D.d + 1) → Set (ModelSurface c)) ∩
      torus (range ∘ (oneHandleDiagram D c hc hdis).upper :
        Fin (D.d + 1) → Set (ModelSurface c))) :
      Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))) :=
    (oneHandleDiagram D c hc hdis).finite_generator
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  obtain ⟨x', hxm⟩ := x'
  obtain ⟨y', hym⟩ := y'
  obtain rfl := hx'
  obtain rfl := hy'
  exact h.toIsSplitAlong.single_apply_eq hp (fun u hu hu' hs μ =>
    hasClassMaslovIndex_glueDisk_iff h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjoint
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (oneHandleDiagram D c hc hdis).isCurveFamily_lower
      (oneHandleDiagram D c hc hdis).isCurveFamily_upper
      (oneHandleDiagram D c hc hdis).crosses (finRotate (D.d + 1)) h.lower_new hp.1 hp.2
      (range_modelCircles D.lower torusLower) (range_modelCircles D.upper handleUpper)
      hls hus hs hu hu' μ)
    x.2 y.2 hxm hym hfin

variable (x y : D.Generator)

/-- The coefficient between two tops is the old one. -/
theorem hatDifferential_top_top
    (hfin : Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y //
          IsCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ},
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ.1)) :
    (oneHandleDiagram D c hc hdis).hatDifferential J'
        (Finsupp.single (oneHandleGenerator hc hdis (Sum.inl x)) 1)
        (oneHandleGenerator hc hdis (Sum.inl y)) =
      D.hatDifferential J (Finsupp.single x 1) y :=
  hatDifferential_gluePoint h h.top_mem x y _ _ rfl rfl hfin

/-- The coefficient between two bottoms is the old one. -/
theorem hatDifferential_bottom_bottom
    (hfin : Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y //
          IsCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ},
      unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ.1)) :
    (oneHandleDiagram D c hc hdis).hatDifferential J'
        (Finsupp.single (oneHandleGenerator hc hdis (Sum.inr x)) 1)
        (oneHandleGenerator hc hdis (Sum.inr y)) =
      D.hatDifferential J (Finsupp.single x 1) y :=
  hatDifferential_gluePoint h h.bottom_mem x y _ _ rfl rfl hfin

/-- Nothing runs from a bottom to a top. -/
theorem hatDifferential_bottom_top :
    (oneHandleDiagram D c hc hdis).hatDifferential J'
        (Finsupp.single (oneHandleGenerator hc hdis (Sum.inr x)) 1)
        (oneHandleGenerator hc hdis (Sum.inl y)) = 0 := by
  have : Finite ↥((torus (range ∘ (oneHandleDiagram D c hc hdis).lower :
        Fin (D.d + 1) → Set (ModelSurface c)) ∩
      torus (range ∘ (oneHandleDiagram D c hc hdis).upper :
        Fin (D.d + 1) → Set (ModelSurface c))) :
      Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))) :=
    (oneHandleDiagram D c hc hdis).finite_generator
  exact h.single_apply_bottom_top x.2.1 y.2.1 (oneHandleGenerator hc hdis (Sum.inr x)).2
    (oneHandleGenerator hc hdis (Sum.inl y)).2

/-- The discs from a top to a bottom are even in number. -/
theorem hatDifferential_top_bottom
    (hfin : Finite (Σ φ : {φ : WhitneyClass
        (torus (range ∘ (oneHandleDiagram D c hc hdis).lower))
        (torus (range ∘ (oneHandleDiagram D c hc hdis).upper))
        (oneHandleGenerator hc hdis (Sum.inl x)).1 (oneHandleGenerator hc hdis (Sum.inr y)).1 //
          IsCounted (range ∘ (oneHandleDiagram D c hc hdis).lower)
            (range ∘ (oneHandleDiagram D c hc hdis).upper) (oneHandleDiagram D c hc hdis).w φ},
      unparametrizedModuli 𝓘(ℝ, Fin (D.d + 1) → ℂ) J'
        (torus (range ∘ (oneHandleDiagram D c hc hdis).lower))
        (torus (range ∘ (oneHandleDiagram D c hc hdis).upper))
        (oneHandleGenerator hc hdis (Sum.inl x)).1 (oneHandleGenerator hc hdis (Sum.inr y)).1
        φ.1)) :
    (oneHandleDiagram D c hc hdis).hatDifferential J'
        (Finsupp.single (oneHandleGenerator hc hdis (Sum.inl x)) 1)
        (oneHandleGenerator hc hdis (Sum.inr y)) = 0 := by
  have : Finite ↥((torus (range ∘ (oneHandleDiagram D c hc hdis).lower :
        Fin (D.d + 1) → Set (ModelSurface c)) ∩
      torus (range ∘ (oneHandleDiagram D c hc hdis).upper :
        Fin (D.d + 1) → Set (ModelSurface c))) :
      Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))) :=
    (oneHandleDiagram D c hc hdis).finite_generator
  obtain ⟨hls, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  have ht := isTurn_summandTurn c hc
  -- each circle lies in the product piece and is kept by the turn
  have hkeep : ∀ (γ : Fin D.d → Circle → D.Surface) (δ : Circle → AngleTorus),
      (∀ i, range (γ i) ⊆ (oldPiece c).source) → range (newMap c ∘ δ) ⊆ torusBand c →
      MapsTo (summandTurn c hc) (range (newMap c ∘ δ)) (range (newMap c ∘ δ)) → ∀ i,
      range (modelCircles D c γ δ i) ⊆ (summandTurn c hc).source ∧
        MapsTo (summandTurn c hc) (range (modelCircles D c γ δ i))
          (range (modelCircles D c γ δ i)) := by
    intro γ δ hγ hδ hm i
    rw [range_modelCircles]
    refine (finRotate (D.d + 1) i).cases ?_ fun j => ?_
    · simp only [Fin.cons_zero]
      exact ⟨hδ.trans (fun p hp => ht.source_eq.ge (Or.inr hp)), hm⟩
    · simp only [Fin.cons_succ]
      have hsub : oldPiece c '' range (γ j) ⊆ (oldPiece c).target :=
        fun p ⟨q, hq, he⟩ => he ▸ (oldPiece c).map_source (hγ j hq)
      exact ⟨hsub.trans (fun p hp => ht.source_eq.ge (Or.inl hp)),
        fun p hp => by rw [ht.apply_old p (hsub hp)]; exact hp⟩
  have hlow := hkeep D.lower torusLower hls h.lower_new ht.mapsTo_lower
  have hup := hkeep D.upper handleUpper hus h.upper_new ht.mapsTo_upper
  have hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (summandTurn c hc).symm (summandTurn c hc).target := by
    have htgt : (summandTurn c hc).target = (summandTurn c hc).source := by
      rw [← (summandTurn c hc).image_source_eq_target, ht.source_eq]
      ext p
      constructor
      · rintro ⟨q, hq | hq, rfl⟩
        exacts [Or.inl (by rwa [ht.apply_old q hq]), Or.inr (ht.mapsTo_piece hq)]
      · rintro (hp | hp)
        exacts [⟨p, Or.inl hp, ht.apply_old p hp⟩,
          ⟨_, Or.inr (ht.mapsTo_piece hp), ht.apply_apply p hp⟩]
    rw [htgt]
    refine ht.contMDiffOn.congr fun p hp => ?_
    have hp' : summandTurn c hc p ∈ (summandTurn c hc).source ∧
        summandTurn c hc (summandTurn c hc p) = p := by
      rw [ht.source_eq] at hp ⊢
      rcases hp with hp | hp
      · exact ⟨Or.inl (by rwa [ht.apply_old p hp]),
          by rw [ht.apply_old p hp, ht.apply_old p hp]⟩
      · exact ⟨Or.inr (ht.mapsTo_piece hp), ht.apply_apply p hp⟩
    conv_lhs => rw [← hp'.2]
    exact (summandTurn c hc).left_inv hp'.1
  refine h.single_apply_top_bottom ht x.2.1 y.2.1
    (oneHandleGenerator hc hdis (Sum.inl x)).2 (oneHandleGenerator hc hdis (Sum.inr y)).2
    (fun v hv hv' hsrc μ => ?_) hfin
  have key : ∀ P Q, mapPoints (D.d + 1) (summandTurn c hc)
        (gluePoint (oldPiece c) ((x : SymmetricProductSpace D.Surface D.d), summandTop c)) = P →
      mapPoints (D.d + 1) (summandTurn c hc)
        (gluePoint (oldPiece c) ((y : SymmetricProductSpace D.Surface D.d), summandBottom c)) = Q →
      ∀ hP : IsWhitneyDisk (torus (range ∘ (oneHandleDiagram D c hc hdis).lower))
        (torus (range ∘ (oneHandleDiagram D c hc hdis).upper)) P Q (turnDisk (summandTurn c hc) v),
      HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ (oneHandleDiagram D c hc hdis).lower)
          (range ∘ (oneHandleDiagram D c hc hdis).upper)
          (Quot.mk _ ⟨_, hP⟩ : WhitneyClass (torus (range ∘ (oneHandleDiagram D c hc hdis).lower))
            (torus (range ∘ (oneHandleDiagram D c hc hdis).upper)) P Q) μ ↔
        HasClassMaslovIndex SymmetricProductSpace.mk
          (range ∘ (oneHandleDiagram D c hc hdis).lower)
          (range ∘ (oneHandleDiagram D c hc hdis).upper)
          (Quot.mk _ ⟨v, hv⟩ : WhitneyClass (torus (range ∘ (oneHandleDiagram D c hc hdis).lower))
            (torus (range ∘ (oneHandleDiagram D c hc hdis).upper)) _ _) μ := by
    rintro _ _ rfl rfl hP
    exact hasClassMaslovIndex_mapped_iff ht.contMDiffOn hes hsrc
      (fun z => turnDisk_apply hsrc z)
      (oneHandleDiagram D c hc hdis).isCurveFamily_lower
      (oneHandleDiagram D c hc hdis).isCurveFamily_upper (oneHandleDiagram D c hc hdis).crosses
      (oneHandleDiagram D c hc hdis).isCurveFamily_lower
      (oneHandleDiagram D c hc hdis).isCurveFamily_upper (oneHandleDiagram D c hc hdis).crosses
      (fun k => (hlow k).1) (fun k => (hup k).1) (fun k => (hlow k).2) (fun k => (hup k).2)
      hv hP μ
  refine key _ _ ?_ ?_ hv'
  · rw [IsTwoPointPair.mapPoints_gluePoint ht
      (mem_piece_generator (hc := hc) (hdis := hdis) x.2.1 (mem_insert _ _)), ht.apply_top]
  · rw [IsTwoPointPair.mapPoints_gluePoint ht
      (mem_piece_generator (hc := hc) (hdis := hdis) y.2.1 (mem_insert_of_mem _ rfl)),
      ht.apply_bottom]

end FloerAnalysis.OneHandle
