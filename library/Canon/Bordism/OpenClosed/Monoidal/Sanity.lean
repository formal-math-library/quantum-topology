/-
Tests for the monoidal structure of the open-closed cobordism category.
-/
import Canon.Bordism.OpenClosed.Monoidal
import Canon.Bordism.OpenClosed.Category.Sanity
import Canon.Bordism.OpenClosed.DisjointUnion.Sanity
import Canon.Bordism.OpenClosed.Generators
import Canon.Bordism.OpenClosed.Word.Sanity
import Canon.Lemmas.OpenClosedBordism.ExchangeClass
import Canon.Lemmas.OpenClosedBordism.GluingComponents
import Canon.Lemmas.OpenClosedTFT.ForgetEquivalence

/-!
# Tests for disjoint union as a monoidal structure

The tensor product is disjoint union, the unit is empty and the structure maps are those of the
canonical diffeomorphisms. On four circles, whiskering the exchange of two circles on the left moves the
last two and whiskering it on the right moves the first two; the associator keeps the first of
three circles first; a union with a broken interval is not a cylinder. A circle is not isomorphic
to the unit, and a tensor product joins no end of one factor to an end of the other. The
associator and the unit isomorphisms join every component to the same component, re-bracketed,
and composites of side by side cobordisms are taken side by side. The category of sequences with
concatenation sits in this one as a monoidal skeleton. On the one-manifolds of sequences every
permutation of the components acts by one class of a relabelling, these compose as the permutations
do, and the permutation `(234)` of an interval, two circles and an interval is the interval beside
the exchange of the pair of circles with the last interval.
-/

noncomputable section

namespace CompactOrientedCurve.MonoidalSanity

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory OpenClosedBordism

theorem tensorObj_eq (X Y : CompactOrientedCurve) : X ⊗ Y = X.sum Y :=
  rfl

theorem tensorUnit_eq : 𝟙_ CompactOrientedCurve = empty :=
  rfl

theorem tensorHom_mk {X Y X' Y' : CompactOrientedCurve} (W : OpenClosedBordism X Y)
    (W' : OpenClosedBordism X' Y') :
    MonoidalCategoryStruct.tensorHom (X₁ := X) (Y₁ := Y) (X₂ := X') (Y₂ := Y')
      (Hom.mk W) (Hom.mk W') = Hom.mk (W.sum W') :=
  rfl

theorem associator_eq (X Y Z : CompactOrientedCurve) :
    (α_ X Y Z).hom = Hom.ofDiffeo (sumAssoc X Y Z) (preserves_sumAssoc X Y Z) :=
  rfl

/-- The disjoint union of the one-manifolds of two sequences is that of their concatenation. -/
theorem ofSeq_tensor_iso_append (l m : List (Fin 2)) :
    Nonempty (ofSeq l ⊗ ofSeq m ≅ ofSeq (l ++ m)) :=
  ⟨ofSeqTensorIso l m⟩

/-- The strict category of sequences under concatenation is monoidally equivalent to this one. -/
theorem forget_monoidal_equivalence :
    (OpenClosedWord.forget.IsEquivalence ∧ Nonempty OpenClosedWord.forget.Monoidal) ∧
      ∀ v w : OpenClosedWord, (v ⊗ w).seq = v.seq ++ w.seq ∧
        Nonempty (OpenClosedWord.forget.obj v ⊗ OpenClosedWord.forget.obj w ≅
          OpenClosedWord.forget.obj ⟨v.seq ++ w.seq⟩) :=
  ⟨⟨OpenClosedWord.isEquivalence_forget, ⟨inferInstance⟩⟩,
    fun v w => ⟨rfl, ⟨OpenClosedWord.tensorIso v w⟩⟩⟩

theorem tensor_id_id (X Y : CompactOrientedCurve) :
    (Hom.id X).tensor (Hom.id Y) = Hom.id (X.sum Y) :=
  Hom.id_tensor_id X Y

theorem tensorHom_eq_tensor {X Y X' Y' : CompactOrientedCurve} (f : Hom X Y) (g : Hom X' Y') :
    MonoidalCategoryStruct.tensorHom (X₁ := X) (Y₁ := Y) (X₂ := X') (Y₂ := Y') f g =
      f.tensor g :=
  rfl

theorem whiskerLeft_id (X Y : CompactOrientedCurve) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) :=
  MonoidalCategory.whiskerLeft_id X Y

/-- Two circles. -/
abbrev twoCircles : CompactOrientedCurve := circle.sum circle

/-- The exchange of two circles, as a morphism. -/
abbrev swap : twoCircles ⟶ twoCircles :=
  Hom.ofDiffeo (sumComm circle circle) (preserves_sumComm circle circle)

theorem not_joined_inl_summands (Z : CompactOrientedCurve) (c : circle.carrier) :
    ¬ Joined (Sum.inl (Sum.inr c) : (twoCircles.sum Z).carrier) (Sum.inl (Sum.inl c)) := fun j =>
  not_joined_inl_inr circle circle c c
    ⟨(j.symm.somePath.map
      (continuous_id.sumElim (continuous_const (y := (Sum.inl c : twoCircles.carrier)))))⟩

theorem whiskerLeft_swap :
    (circle.sum circle) ◁ (Hom.ofDiffeo (sumComm circle circle) (preserves_sumComm circle circle)
        : (circle.sum circle) ⟶ (circle.sum circle)) =
      Hom.ofDiffeo
        (sumCongr (Diffeomorph.refl (𝓡∂ 1) (circle.sum circle).carrier ∞) (sumComm circle circle))
        (preserves_sumCongr (Manifold.Orientation.preserves_diffeomorph_refl _)
          (preserves_sumComm circle circle)) :=
  (congrArg (fun u => Hom.tensor u swap) (Hom.ofDiffeo_refl twoCircles).symm).trans
    (Hom.ofDiffeo_tensor_ofDiffeo _ _ _ _)

theorem whiskerRight_swap (Z : CompactOrientedCurve) :
    swap ▷ Z =
      Hom.ofDiffeo (sumCongr (sumComm circle circle) (Diffeomorph.refl (𝓡∂ 1) Z.carrier ∞))
        (preserves_sumCongr (preserves_sumComm circle circle)
          (Manifold.Orientation.preserves_diffeomorph_refl _)) :=
  (congrArg (fun u => Hom.tensor swap u) (Hom.ofDiffeo_refl Z).symm).trans
    (Hom.ofDiffeo_tensor_ofDiffeo _ _ _ _)

theorem whiskerRight_swap_ne_whiskerLeft_swap :
    swap ▷ twoCircles ≠ twoCircles ◁ swap := by
  intro h
  have h := (whiskerRight_swap twoCircles).symm.trans (h.trans whiskerLeft_swap)
  let c : circle.carrier := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  exact not_equiv_ofDiffeo_of_not_joined _ _ (x := Sum.inl (Sum.inl c))
    (not_joined_inl_summands twoCircles c) (Hom.mk_eq_mk_iff.1 h)

theorem swap_tensor_swap_ne_id : swap ⊗ₘ swap ≠ 𝟙 (twoCircles ⊗ twoCircles) := by
  intro h
  let c : circle.carrier := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  refine not_equiv_ofDiffeo_of_not_joined
    (preserves_sumCongr (preserves_sumComm circle circle) (preserves_sumComm circle circle))
    (Manifold.Orientation.preserves_diffeomorph_refl (twoCircles.sum twoCircles).orientation)
    (x := Sum.inl (Sum.inl c)) (not_joined_inl_summands twoCircles c) (Hom.mk_eq_mk_iff.1 ?_)
  exact (Hom.ofDiffeo_tensor_ofDiffeo _ _ _ _).symm.trans
    (h.trans (Hom.ofDiffeo_refl (twoCircles.sum twoCircles)).symm)

/-- The exchange of two circles put on the right of two others is no cylinder. -/
theorem id_tensor_swap_ne_id :
    (Hom.id (circle.sum circle)).tensor
        (Hom.ofDiffeo (sumComm circle circle) (preserves_sumComm circle circle)) ≠
      Hom.id ((circle.sum circle).sum (circle.sum circle)) := by
  intro h
  let c : circle.carrier := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  refine not_equiv_ofDiffeo_of_not_joined _
    (Manifold.Orientation.preserves_diffeomorph_refl (twoCircles.sum twoCircles).orientation)
    (x := Sum.inr (Sum.inl c)) ?_
    (Hom.mk_eq_mk_iff.1
      (whiskerLeft_swap.symm.trans (h.trans (Hom.ofDiffeo_refl (twoCircles.sum twoCircles)).symm)))
  exact fun j => not_joined_inl_inr circle circle c c
    ⟨j.symm.somePath.map
      ((continuous_const (y := (Sum.inl c : twoCircles.carrier))).sumElim continuous_id)⟩

theorem associator_keeps_first_circle :
    (α_ circle circle circle).hom ≫ (circle ◁ swap) ≫ (α_ circle circle circle).inv ≠
      swap ▷ circle := by
  intro h
  rw [whiskerRight_swap,
    show circle ◁ swap = _ from
      (congrArg (fun u => Hom.tensor u swap) (Hom.ofDiffeo_refl circle).symm).trans
        (Hom.ofDiffeo_tensor_ofDiffeo _ _ _ _)] at h
  have h' := (congrArg (Hom.comp _) (Hom.ofDiffeo_comp_ofDiffeo _ _ _ _)).symm.trans h
  have h'' := (Hom.ofDiffeo_comp_ofDiffeo (sumAssoc circle circle circle)
    (preserves_sumAssoc circle circle circle) _ _).symm.trans h'
  let c : circle.carrier := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  exact not_equiv_ofDiffeo_of_not_joined _ _ (x := Sum.inl (Sum.inl c))
    (fun j => not_joined_inl_summands circle c j.symm) (Hom.mk_eq_mk_iff.1 h'')

theorem isEmpty_tensorUnit : IsEmpty (𝟙_ CompactOrientedCurve).carrier :=
  inferInstanceAs (IsEmpty CompactOrientedCurve.empty.carrier)

theorem rightUnitor_conjugate_swap :
    (ρ_ twoCircles).inv ≫ (swap ▷ 𝟙_ CompactOrientedCurve) ≫ (ρ_ twoCircles).hom = swap :=
  (Iso.inv_comp_eq _).2 (rightUnitor_naturality swap)

theorem broken_interval_tensor_id_ne_id :
    (CategoryStruct.comp (X := interval) (Y := CompactOrientedCurve.empty) (Z := interval)
        (Hom.mk halfDiscCap) (Hom.mk halfDisc)) ⊗ₘ (𝟙 circle) ≠ 𝟙 (interval ⊗ circle) := by
  intro h
  let x : interval.carrier := (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1)
  let G := glue halfDiscCap halfDisc
  have h' : Hom.mk (G.sum (cylinder circle)) = Hom.mk (cylinder (interval.sum circle)) :=
    (congrArg (fun u => Hom.tensor u (Hom.id circle))
      (Hom.mk_comp_mk (isGluing_glue halfDiscCap halfDisc))).symm.trans h
  obtain ⟨j⟩ := ((Hom.mk_eq_mk_iff.1 h').joined_iff (Sum.inl x) (Sum.inl x)).2
    (CylinderSanity.joined_inEnd_outEnd (interval.sum circle) (Sum.inl x))
  exact not_joined_glue_empty halfDiscCap halfDisc x x
    ⟨j.map (continuous_id.sumElim (continuous_const (y := G.inEnd x)))⟩

/-- The circle is not isomorphic to the unit: a composite through the empty one-manifold joins
no incoming point to an outgoing one, and the cylinder does. -/
theorem isEmpty_circle_iso_unit : IsEmpty (circle ≅ 𝟙_ CompactOrientedCurve) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨W, hW⟩ := Hom.exists_rep (X := circle) (Y := CompactOrientedCurve.empty) e.hom
  obtain ⟨V, hV⟩ := Hom.exists_rep (X := CompactOrientedCurve.empty) (Y := circle) e.inv
  have h : (Hom.mk W).comp (Hom.mk V) = Hom.id circle := by
    rw [hW, hV]
    exact e.hom_inv_id
  rw [Hom.mk_comp_mk (isGluing_glue W V)] at h
  let c : circle.carrier := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  exact not_joined_glue_empty W V c c
    (((Hom.mk_eq_mk_iff.1 h).joined_iff c c).2 (CylinderSanity.joined_inEnd_outEnd circle c))

/-- Whatever the factors, their tensor product joins no incoming point of the first to an
outgoing point of the second. -/
theorem not_joined_of_mk_eq_tensorHom {X Y X' Y' : CompactOrientedCurve}
    (f : X ⟶ Y) (g : X' ⟶ Y') (V : OpenClosedBordism (X.sum X') (Y.sum Y'))
    (hV : Hom.mk V = MonoidalCategoryStruct.tensorHom f g) (x : X.carrier) (y : Y'.carrier) :
    ¬ Joined (V.inEnd (Sum.inl x)) (V.outEnd (Sum.inr y)) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep (X := X) (Y := Y) f
  obtain ⟨W', rfl⟩ := Hom.exists_rep (X := X') (Y := Y') g
  intro j
  have hj := ((Hom.mk_eq_mk_iff.1 hV).joined_iff (Sum.inl x) (Sum.inr y)).1 j
  obtain ⟨γ⟩ := hj
  have hc : IsClopen (Set.range (Sum.inl : W.carrier → W.carrier ⊕ W'.carrier)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  obtain ⟨z, hz⟩ := (isPreconnected_range γ.continuous).subset_isClopen hc
    ⟨_, ⟨0, γ.source⟩, ⟨W.inEnd x, rfl⟩⟩ ⟨1, γ.target⟩
  exact Sum.inl_ne_inr (hz : Sum.inl z = Sum.inr (W'.outEnd y))

/-- The associator sends the three summands to the three summands, in the same order. -/
theorem associator_joins (X Y Z : CompactOrientedCurve)
    (V : OpenClosedBordism ((X.sum Y).sum Z) (X.sum (Y.sum Z)))
    (hV : Hom.mk V = (α_ X Y Z).hom) (x : X.carrier) (y : Y.carrier) (z : Z.carrier) :
    Joined (V.inEnd (Sum.inl (Sum.inl x))) (V.outEnd (Sum.inl x)) ∧
      Joined (V.inEnd (Sum.inl (Sum.inr y))) (V.outEnd (Sum.inr (Sum.inl y))) ∧
      Joined (V.inEnd (Sum.inr z)) (V.outEnd (Sum.inr (Sum.inr z))) ∧
      ¬ Joined (V.inEnd (Sum.inl (Sum.inl x))) (V.outEnd (Sum.inr (Sum.inl y))) := by
  have h := fun p q =>
    ((Hom.mk_eq_mk_iff.1 (hV : Hom.mk V = Hom.ofDiffeo (sumAssoc X Y Z) _)).joined_iff p q).trans
      (joined_ofDiffeo_iff _ _ p q)
  refine ⟨(h _ _).2 (Joined.refl _), (h _ _).2 (Joined.refl _), (h _ _).2 (Joined.refl _),
    fun j => ?_⟩
  obtain ⟨γ⟩ := (h _ _).1 j
  exact not_joined_inl_inr X Y x y
    ⟨γ.map ((continuous_id (X := (X.sum Y).carrier)).sumElim
      (continuous_const (y := (Sum.inl x : (X.sum Y).carrier))))⟩

/-- The right unit isomorphism joins every point to itself. -/
theorem rightUnitor_joins (X : CompactOrientedCurve)
    (V : OpenClosedBordism (X.sum CompactOrientedCurve.empty) X)
    (hV : Hom.mk V = (ρ_ X).hom) (x : X.carrier) :
    Joined (V.inEnd (Sum.inl x)) (V.outEnd x) :=
  ((Hom.mk_eq_mk_iff.1 (hV : Hom.mk V = Hom.ofDiffeo (sumEmpty X) _)).joined_iff _ _).2
    ((joined_ofDiffeo_iff _ _ _ _).2 (Joined.refl _))

/-- The left unit isomorphism joins every point to itself. -/
theorem leftUnitor_joins (X : CompactOrientedCurve)
    (V : OpenClosedBordism (CompactOrientedCurve.empty.sum X) X)
    (hV : Hom.mk V = (λ_ X).hom) (x : X.carrier) :
    Joined (V.inEnd (Sum.inr x)) (V.outEnd x) :=
  ((Hom.mk_eq_mk_iff.1 (hV : Hom.mk V = Hom.ofDiffeo (emptySum X) _)).joined_iff _ _).2
    ((joined_ofDiffeo_iff _ _ _ _).2 (Joined.refl _))

/-- A broken interval beside an untouched circle is the composite of a half disc beside a circle
and a half disc the other way beside the circle. -/
theorem tensor_broken_interval :
    CategoryStruct.comp (X := interval.sum circle) (Y := CompactOrientedCurve.empty.sum circle)
        (Z := interval.sum circle)
        ((Hom.mk halfDiscCap).tensor (Hom.id circle)) ((Hom.mk halfDisc).tensor (Hom.id circle)) =
      ((Hom.mk halfDiscCap).comp (Hom.mk halfDisc)).tensor (Hom.id circle) :=
  (Hom.tensor_comp_tensor _ _ _ _).trans (congrArg _ (Hom.comp_id _))

/-- A closed window beside an untouched circle keeps its window: the tensor product with it is no
identity, on either side. -/
theorem window_tensor_ne_id :
    (Hom.mk (glue zipper cozipper)).tensor (Hom.id circle) ≠ Hom.id (circle.sum circle) ∧
      (Hom.id circle).tensor (Hom.mk (glue zipper cozipper)) ≠ Hom.id (circle.sum circle) := by
  have he : (cylinder (circle.sum circle)).freeBoundary = ∅ := by
    rw [CylinderSanity.freeBoundary_cylinder]
    refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have hb : (𝓡∂ 1).boundary (circle.sum circle).carrier =
        Sum.inl '' (𝓡∂ 1).boundary circle.carrier ∪ Sum.inr '' (𝓡∂ 1).boundary circle.carrier :=
      ModelWithCorners.boundary_disjointUnion
    have h0 : (𝓡∂ 1).boundary (Manifold.OverHalfSpace 1 Circle) = ∅ :=
      ModelWithCorners.Boundaryless.boundary_eq_empty
    rcases hb.subset hp with ⟨x, hx, -⟩ | ⟨x, hx, -⟩ <;>
      exact (Set.mem_empty_iff_false x).1 (h0.subset hx)
  obtain ⟨w, hw⟩ := GeneratorsSanity.window_freeBoundary.1
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    refine (Equiv.freeBoundary_nonempty (Hom.mk_eq_mk_iff.1 h) ?_).ne_empty he <;>
    rw [DisjointUnionSanity.freeBoundary_sum]
  · exact ⟨_, Or.inl ⟨w, hw, rfl⟩⟩
  · exact ⟨_, Or.inr ⟨w, hw, rfl⟩⟩

open OpenClosedTFT in
/-- As in (3.18), (3.19) and (3.21): to every bijection of the circles and of the intervals of two
sequences belongs a morphism between their one-manifolds which is the class of a diffeomorphism
carrying the components that way; the trivial bijection gives the identity, composites are those of
the products, and the exchange of two blocks is the exchange of the two factors of a tensor
product. -/
theorem exists_permutation_action :
    ∃ P : ∀ v w : OpenClosedWord, (Circles v.seq ≃ Circles w.seq) →
        (Intervals v.seq ≃ Intervals w.seq) → (v.toCurve ⟶ w.toCurve),
      (∀ v w σ τ, ∃ (φ : v.toCurve.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ w.toCurve.carrier)
          (hφ : v.toCurve.orientation.Preserves w.toCurve.orientation φ),
          P v w σ τ = Hom.ofDiffeo φ hφ ∧
            (CurvePieces.ofSeq v.seq).Carries (CurvePieces.ofSeq w.seq) φ σ τ) ∧
      (∀ v, P v v (_root_.Equiv.refl _) (_root_.Equiv.refl _) = 𝟙 v.toCurve) ∧
      (∀ u v w σ τ σ' τ', P u v σ τ ≫ P v w σ' τ' = P u w (σ.trans σ') (τ.trans τ')) ∧
      ∀ v w, P (v ⊗ w) (w ⊗ v)
          ((Circles.append v.seq w.seq).trans ((_root_.Equiv.sumComm _ _).trans
            (Circles.append w.seq v.seq).symm))
          ((Intervals.append v.seq w.seq).trans ((_root_.Equiv.sumComm _ _).trans
            (Intervals.append w.seq v.seq).symm)) =
        (OpenClosedWord.tensorIso v w).inv ≫
          (show v.toCurve ⊗ w.toCurve ⟶ w.toCurve ⊗ v.toCurve from
            Hom.ofDiffeo (sumComm v.toCurve w.toCurve) (preserves_sumComm v.toCurve w.toCurve)) ≫
          (OpenClosedWord.tensorIso w v).hom := by
  obtain ⟨P, h1, h2, h3, h4⟩ := OpenClosedWord.WordSanity.exists_permutation_family
  refine ⟨fun v w σ τ => OpenClosedWord.forget.map (P v w σ τ), h1,
    fun v => (congrArg _ (h2 v)).trans (OpenClosedWord.forget.map_id v),
    fun u v w σ τ σ' τ' => ((OpenClosedWord.forget.map_comp _ _).symm).trans
      (congrArg _ (h3 u v w σ τ σ' τ')), fun v w => ?_⟩
  exact (congrArg _ (h4 v w)).trans (OpenClosedWord.forget_exchange v w)

/-- The example `(234)` of (3.19) in the one-manifolds: the morphism from that of `(1, 0, 0, 1)` to
that of `(1, 1, 0, 0)` is the first interval beside the exchange of the two circles with the last
interval. -/
theorem permutation_234 :
    OpenClosedWord.forget.map
        (OpenClosedWord.interval ◁
          (β_ (OpenClosedWord.circle ⊗ OpenClosedWord.circle) OpenClosedWord.interval).hom) =
      (OpenClosedWord.tensorIso _ _).inv ≫
        (OpenClosedWord.interval.toCurve ◁ ((OpenClosedWord.tensorIso _ _).inv ≫
          (show (OpenClosedWord.circle ⊗ OpenClosedWord.circle).toCurve ⊗
              OpenClosedWord.interval.toCurve ⟶ OpenClosedWord.interval.toCurve ⊗
              (OpenClosedWord.circle ⊗ OpenClosedWord.circle).toCurve from
            Hom.ofDiffeo (sumComm _ _) (preserves_sumComm _ _)) ≫
          (OpenClosedWord.tensorIso _ _).hom)) ≫
        (OpenClosedWord.tensorIso _ _).hom := by
  refine (OpenClosedWord.inducingFunctorData.whiskerLeft_eq _ _).trans ?_
  congr 1

end CompactOrientedCurve.MonoidalSanity

end
