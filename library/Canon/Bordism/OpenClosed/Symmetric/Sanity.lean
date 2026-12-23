/-
Tests for the symmetry of the open-closed cobordism category.
-/
import Canon.Bordism.OpenClosed.Cylinder.Sanity
import Canon.Bordism.OpenClosed.Symmetric
import Canon.Bordism.OpenClosed.Word.Sanity
import Canon.Lemmas.FurtherTheory.OpenClosedExchange
import Canon.Lemmas.OpenClosedBordism.ExchangeClass
import Canon.Lemmas.OpenClosedBordism.GluingComponents
import Canon.Lemmas.OpenClosedTFT.ForgetEquivalence

/-!
# Tests for the symmetry

The braiding is the exchange of the summands, an involution. It joins a point to the same
component of the other summand and to nothing else, so on two copies of a non-empty one-manifold
it is not the identity, on two circles or two intervals in particular. Relabelled cylinders
compose as the permutations of the components and determine them. A circle carried past two
others by the braiding gives a permutation of order three. Whatever the braiding of this
monoidal category, no component stays on the side of its summand. To the bijections of the
components of two sequences belong morphisms
which compose as in (3.21), that of a block exchange being the braiding. The inclusion of the
sequences is braided and carries their exchange to this one.
-/

noncomputable section

namespace CompactOrientedCurve.SymmetricSanity

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory OpenClosedBordism

theorem braiding_eq (X Y : CompactOrientedCurve) :
    (β_ X Y).hom = Hom.ofDiffeo (sumComm X Y) (preserves_sumComm X Y) :=
  rfl

theorem braiding_circle_ne_id : (β_ circle circle).hom ≠ 𝟙 (circle ⊗ circle) :=
  Hom.ofDiffeo_sumComm_circle_ne_id (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)

theorem exchangeIso_circle_ne_id :
    (symmetricCategory.exchange circle circle).hom ≠ 𝟙 (circle.sum circle) :=
  Hom.ofDiffeo_sumComm_circle_ne_id (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)

/-- Whiskering the exchange of two circles on the left by two circles fixes the first two of the
four circles and exchanges the last two. -/
theorem whiskerLeft_braiding :
    (circle ⊗ circle) ◁ (β_ circle circle).hom =
      Hom.ofDiffeo
        (sumCongr (Diffeomorph.refl (𝓡∂ 1) (circle.sum circle).carrier ∞) (sumComm circle circle))
        (preserves_sumCongr (Manifold.Orientation.preserves_diffeomorph_refl _)
          (preserves_sumComm circle circle)) :=
  (congrArg (fun u => Hom.tensor u (Hom.ofDiffeo (sumComm circle circle) _))
    (Hom.ofDiffeo_refl (circle.sum circle)).symm).trans
      (Hom.ofDiffeo_tensor_ofDiffeo _ _ _ _)

/-- The permutation may equally be read at the source end of the cylinder. -/
theorem braiding_eq_relabelIn (X Y : CompactOrientedCurve) :
    (β_ X Y).hom = Hom.mk ((cylinder (Y.sum X)).relabelIn (sumComm X Y) (preserves_sumComm X Y)) :=
  Hom.mk_eq_mk_iff.2 (relabelIn_cylinder_equiv (sumComm X Y) (preserves_sumComm X Y))

theorem braiding_braiding (X Y : CompactOrientedCurve) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ :=
  SymmetricCategory.symmetry X Y

theorem braiding_interval_ne_id : (β_ interval interval).hom ≠ 𝟙 (interval ⊗ interval) := by
  intro h
  let x : interval.carrier := (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1)
  exact not_equiv_ofDiffeo_of_not_joined (preserves_sumComm interval interval)
    (Manifold.Orientation.preserves_diffeomorph_refl (interval.sum interval).orientation)
    (x := Sum.inl x) (fun j => not_joined_inl_inr interval interval x x j.symm)
    (Hom.mk_eq_mk_iff.1 (h.trans (Hom.ofDiffeo_refl (interval.sum interval)).symm))

/-- The braiding is the named exchange. -/
theorem braiding_eq_exchangeIso (X Y : CompactOrientedCurve) :
    (β_ X Y).hom = (symmetricCategory.exchange X Y).hom :=
  rfl

theorem exchangeIso_interval_ne_id :
    (symmetricCategory.exchange interval interval).hom ≠ 𝟙 (interval.sum interval) :=
  braiding_interval_ne_id

/-- The exchange of a disjoint union with a third summand exchanges blocks: it first carries the
third past the second, then past the first. -/
theorem exchange_block (X Y Z : CompactOrientedCurve) :
    (symmetricCategory.exchange (X.sum Y) Z).hom =
      (α_ X Y Z).hom ≫ (X ◁ (symmetricCategory.exchange Y Z).hom) ≫ (α_ X Z Y).inv ≫
        ((symmetricCategory.exchange X Z).hom ▷ Y) ≫ (α_ Z X Y).hom :=
  BraidedCategory.braiding_tensor_left_hom X Y Z

/-- An exchange of a disjoint union with a third summand is made of two exchanges of
neighbours. -/
theorem braiding_tensor (X Y Z : CompactOrientedCurve) :
    Hom.ofDiffeo (sumComm (X.sum Y) Z) (preserves_sumComm (X.sum Y) Z) =
      (α_ X Y Z).hom ≫ (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((β_ X Z).hom ▷ Y) ≫ (α_ Z X Y).hom :=
  (braiding_eq (X ⊗ Y) Z).symm.trans (BraidedCategory.braiding_tensor_left_hom X Y Z)

/-- Exchanges of neighbours satisfy the braid relation: the two ways to reverse three summands
give one morphism. -/
theorem braid_relation (X Y Z : CompactOrientedCurve) :
    (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫ (Y ◁ (β_ X Z).hom) ≫ (α_ Y Z X).inv ≫
        ((β_ Y Z).hom ▷ X) ≫ (α_ Z Y X).hom =
      (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫ ((β_ X Z).hom ▷ Y) ≫ (α_ Z X Y).hom ≫
        (Z ◁ (β_ X Y).hom) :=
  BraidedCategory.yang_baxter X Y Z

/-- Exchanges of disjoint pairs of neighbours commute. -/
theorem braiding_commute (X Y Z W : CompactOrientedCurve) :
    ((X ⊗ Y) ◁ (β_ Z W).hom) ≫ ((β_ X Y).hom ▷ (W ⊗ Z)) =
      ((β_ X Y).hom ▷ (Z ⊗ W)) ≫ ((Y ⊗ X) ◁ (β_ Z W).hom) :=
  whisker_exchange _ _

/-- The source's example: the permutation `(234)` of an interval, two circles and an interval is
the cylinder relabelled by fixing the first interval and carrying the last past the circles. -/
theorem permutation_234 :
    interval ◁ (β_ (circle ⊗ circle) interval).hom =
      Hom.ofDiffeo
        (sumCongr (Diffeomorph.refl (𝓡∂ 1) interval.carrier ∞)
          (sumComm (circle.sum circle) interval))
        (preserves_sumCongr (Manifold.Orientation.preserves_diffeomorph_refl _)
          (preserves_sumComm (circle.sum circle) interval)) :=
  (congrArg (fun u => Hom.tensor u (Hom.ofDiffeo (sumComm (circle.sum circle) interval) _))
    (Hom.ofDiffeo_refl interval).symm).trans (Hom.ofDiffeo_tensor_ofDiffeo _ _ _ _)

/-- Three circles, the first carried past the other two. -/
abbrev rotation : (circle ⊗ circle) ⊗ circle ⟶ (circle ⊗ circle) ⊗ circle :=
  (α_ circle circle circle).hom ≫ (β_ circle (circle ⊗ circle)).hom

theorem rotation_ne_id : rotation ≠ 𝟙 ((circle ⊗ circle) ⊗ circle) := by
  intro h
  let c : circle.carrier := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  exact not_equiv_ofDiffeo_of_not_joined
    ((preserves_sumAssoc circle circle circle).diffeomorph_trans
      (preserves_sumComm circle (circle.sum circle)))
    (Manifold.Orientation.preserves_diffeomorph_refl ((circle.sum circle).sum circle).orientation)
    (x := Sum.inl (Sum.inl c))
    (fun j => not_joined_inl_inr (circle.sum circle) circle (Sum.inl c) c j.symm)
    (Hom.mk_eq_mk_iff.1 ((Hom.ofDiffeo_comp_ofDiffeo _ _ _ _).symm.trans
      (h.trans (Hom.ofDiffeo_refl _).symm)))

theorem rotation_sq_ne_id : rotation ≫ rotation ≠ 𝟙 ((circle ⊗ circle) ⊗ circle) := by
  intro h
  let f := (sumAssoc circle circle circle).trans (sumComm circle (circle.sum circle))
  have hf := (preserves_sumAssoc circle circle circle).diffeomorph_trans
    (preserves_sumComm circle (circle.sum circle))
  have e : rotation = Hom.ofDiffeo f hf := Hom.ofDiffeo_comp_ofDiffeo _ _ _ _
  rw [e] at h
  let c : circle.carrier := Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1
  exact not_equiv_ofDiffeo_of_not_joined (hf.diffeomorph_trans hf)
    (Manifold.Orientation.preserves_diffeomorph_refl ((circle.sum circle).sum circle).orientation)
    (x := Sum.inl (Sum.inl c))
    (fun j => not_joined_inl_inr circle circle c c
      ⟨j.symm.somePath.map (continuous_id.sumElim
        (continuous_const (y := (Sum.inl c : (circle.sum circle).carrier))))⟩)
    (Hom.mk_eq_mk_iff.1 ((Hom.ofDiffeo_comp_ofDiffeo f hf f hf).symm.trans
      (h.trans (Hom.ofDiffeo_refl _).symm)))

theorem rotation_cube : rotation ≫ rotation ≫ rotation = 𝟙 ((circle ⊗ circle) ⊗ circle) := by
  let f := (sumAssoc circle circle circle).trans (sumComm circle (circle.sum circle))
  have hf := (preserves_sumAssoc circle circle circle).diffeomorph_trans
    (preserves_sumComm circle (circle.sum circle))
  have e : rotation = Hom.ofDiffeo f hf := Hom.ofDiffeo_comp_ofDiffeo _ _ _ _
  rw [e]
  exact (congrArg (Hom.comp _) (Hom.ofDiffeo_comp_ofDiffeo f hf f hf)).trans
    ((Hom.ofDiffeo_comp_ofDiffeo _ _ _ _).trans
      ((Hom.ofDiffeo_congr _ _ fun p => by rcases p with ((p | p) | p) <;> rfl).trans
        (Hom.ofDiffeo_refl _)))

/-- The exchange joins a point of either summand to the points of its own component in that
summand on the other side of the target, and to no other outgoing point. -/
theorem braiding_joins_iff {X Y : CompactOrientedCurve} {V : OpenClosedBordism (X.sum Y) (Y.sum X)}
    (h : Hom.mk V = (β_ X Y).hom) (x x' : X.carrier) (y y' : Y.carrier) :
    (Joined (V.inEnd (Sum.inl x)) (V.outEnd (Sum.inr x')) ↔ Joined x x') ∧
      ¬ Joined (V.inEnd (Sum.inl x)) (V.outEnd (Sum.inl y')) ∧
      (Joined (V.inEnd (Sum.inr y)) (V.outEnd (Sum.inl y')) ↔ Joined y y') ∧
      ¬ Joined (V.inEnd (Sum.inr y)) (V.outEnd (Sum.inr x')) := by
  have e : V.Equiv (OpenClosedBordism.ofDiffeo (sumComm X Y) (preserves_sumComm X Y)) :=
    Hom.mk_eq_mk_iff.1 h
  have key : ∀ p q, Joined (V.inEnd p) (V.outEnd q) ↔ Joined p ((sumComm X Y).symm q) := fun p q =>
    (e.joined_iff p q).trans (joined_ofDiffeo_iff _ (preserves_sumComm X Y) p q)
  refine ⟨(key (Sum.inl x) (Sum.inr x')).trans ⟨fun j => ?_, fun j => ?_⟩, fun j => ?_,
    (key (Sum.inr y) (Sum.inl y')).trans ⟨fun j => ?_, fun j => ?_⟩, fun j => ?_⟩
  · exact ⟨j.somePath.map (continuous_id.sumElim (continuous_const (y := x)))⟩
  · exact ⟨j.somePath.map continuous_inl⟩
  · exact not_joined_inl_inr X Y x y' ((key (Sum.inl x) (Sum.inl y')).1 j)
  · exact ⟨j.somePath.map ((continuous_const (y := y)).sumElim continuous_id)⟩
  · exact ⟨j.somePath.map continuous_inr⟩
  · exact not_joined_inl_inr X Y x' y ((key (Sum.inr y) (Sum.inr x')).1 j).symm

/-- On two copies of a non-empty one-manifold the exchange is not the identity. -/
theorem braiding_self_ne_id (X : CompactOrientedCurve) [Nonempty X.carrier] :
    (β_ X X).hom ≠ 𝟙 (X ⊗ X) := fun h => by
  obtain ⟨x⟩ := (inferInstance : Nonempty X.carrier)
  exact (braiding_joins_iff (V := cylinder (X.sum X)) h.symm x x x x).2.1
    (CylinderSanity.joined_inEnd_outEnd (X.sum X) (Sum.inl x))

/-- The named exchange of two copies of a non-empty one-manifold is not the identity. -/
theorem exchangeIso_self_ne_id (X : CompactOrientedCurve) [Nonempty X.carrier] :
    (symmetricCategory.exchange X X).hom ≠ 𝟙 (X.sum X) :=
  braiding_self_ne_id X

/-- Each component of the exchange runs from a summand of the source to the same summand on the
other side of the target. -/
theorem braiding_joins {X Y : CompactOrientedCurve} {V : OpenClosedBordism (X.sum Y) (Y.sum X)}
    (h : Hom.mk V = (β_ X Y).hom) (x : X.carrier) (y : Y.carrier) :
    Joined (V.inEnd (Sum.inl x)) (V.outEnd (Sum.inr x)) ∧
      Joined (V.inEnd (Sum.inr y)) (V.outEnd (Sum.inl y)) := by
  have e : V.Equiv (OpenClosedBordism.ofDiffeo (sumComm X Y) (preserves_sumComm X Y)) :=
    Hom.mk_eq_mk_iff.1 h
  exact ⟨(e.joined_iff (Sum.inl x) (Sum.inr x)).2
      (CylinderSanity.joined_inEnd_outEnd (X.sum Y) (Sum.inl x)),
    (e.joined_iff (Sum.inr y) (Sum.inl y)).2
      (CylinderSanity.joined_inEnd_outEnd (X.sum Y) (Sum.inr y))⟩

/-- No component of the exchange stays on its side. -/
theorem braiding_not_joins {X : CompactOrientedCurve} {V : OpenClosedBordism (X.sum X) (X.sum X)}
    (h : Hom.mk V = (β_ X X).hom) (x y : X.carrier) :
    ¬ Joined (V.inEnd (Sum.inl x)) (V.outEnd (Sum.inl y)) := by
  have e : V.Equiv (OpenClosedBordism.ofDiffeo (sumComm X X) (preserves_sumComm X X)) :=
    Hom.mk_eq_mk_iff.1 h
  intro j
  have j' := (e.joined_iff (Sum.inl x) (Sum.inl y)).1 j
  exact not_joined_inl_inr X X x y ⟨(j'.somePath.map continuous_snd).cast
    (congrArg Prod.snd (CylinderSanity.inEnd_cylinder (X.sum X) (Sum.inl x))).symm
    (congrArg Prod.snd (CylinderSanity.outEnd_cylinder (X.sum X) (Sum.inr y))).symm⟩

/-- As in (3.21), cylinders relabelled by permutations of the components compose as the
permutations do. -/
theorem relabelled_comp {X Y Z : CompactOrientedCurve}
    (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier) (hf : X.orientation.Preserves Y.orientation f)
    (g : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Z.carrier) (hg : Y.orientation.Preserves Z.orientation g) :
    (isoOfDiffeo f hf).hom ≫ (isoOfDiffeo g hg).hom =
      (isoOfDiffeo (f.trans g) (hf.diffeomorph_trans hg)).hom :=
  Hom.ofDiffeo_comp_ofDiffeo f hf g hg

/-- As in (3.19), a relabelled cylinder determines the permutation of the components. -/
theorem relabelled_injective {X Y : CompactOrientedCurve}
    {f g : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier} (hf : X.orientation.Preserves Y.orientation f)
    (hg : X.orientation.Preserves Y.orientation g) (h : Hom.ofDiffeo f hf = Hom.ofDiffeo g hg)
    (x : X.carrier) : Joined (f x) (g x) :=
  by_contra fun hj => not_equiv_ofDiffeo_of_not_joined hf hg hj (Hom.mk_eq_mk_iff.1 h)

/-- Exchanging before or after two cobordisms gives one morphism, equal summands or not: this is
the naturality of the exchange. -/
theorem exchange_natural {X X' Y Y' : CompactOrientedCurve} (f : X ⟶ Y) (g : X' ⟶ Y') :
    Hom.tensor f g ≫ (symmetricCategory.exchange Y Y').hom =
      (symmetricCategory.exchange X X').hom ≫ Hom.tensor g f :=
  Hom.tensor_comp_braiding f g

/-- The inclusion of the category of sequences carries the symmetry there to this one: its
comparison of concatenation with disjoint union turns one exchange into the other. -/
theorem forget_carries_braiding (v w : OpenClosedWord) :
    OpenClosedWord.forget.map (β_ v w).hom =
      (OpenClosedWord.tensorIso v w).inv ≫ (β_ v.toCurve w.toCurve).hom ≫
        (OpenClosedWord.tensorIso w v).hom :=
  OpenClosedWord.forget_exchange v w

/-- The inclusion of the category of sequences is a symmetric monoidal equivalence. -/
theorem forget_symmetric_equivalence :
    OpenClosedWord.forget.IsEquivalence ∧ Nonempty OpenClosedWord.forget.Braided :=
  ⟨OpenClosedWord.isEquivalence_forget, ⟨inferInstance⟩⟩

/-- The inclusion of the category of sequences respects the two symmetries through the comparison
of concatenation with disjoint union. -/
theorem forget_μ_braiding (v w : OpenClosedWord) :
    Functor.LaxMonoidal.μ OpenClosedWord.forget v w ≫ OpenClosedWord.forget.map (β_ v w).hom =
      (β_ v.toCurve w.toCurve).hom ≫ Functor.LaxMonoidal.μ OpenClosedWord.forget w v :=
  Functor.LaxBraided.braided v w

/-- The laws force the exchange of sides: neither in this braiding nor in any other one of this
monoidal category does a component run from a point of the first summand to one of the second. -/
theorem every_braiding_changes_sides (B : BraidedCategory CompactOrientedCurve)
    {X Y : CompactOrientedCurve} {V V' : OpenClosedBordism (X.sum Y) (Y.sum X)}
    (h : Hom.mk V = (symmetricCategory.exchange X Y).hom)
    (h' : Hom.mk V' = (B.braiding X Y).hom) (x : X.carrier)
    (y : Y.carrier) :
    ¬ Joined (V.inEnd (Sum.inl x)) (V.outEnd (Sum.inl y)) ∧
      ¬ Joined (V'.inEnd (Sum.inl x)) (V'.outEnd (Sum.inl y)) :=
  ⟨FurtherTheory.braiding_not_joins_of_naturality symmetricCategory.toBraidedCategory h x y,
    FurtherTheory.braiding_not_joins_of_naturality B h' x y⟩

/-- So neither this braiding nor any other one of this monoidal category leaves two copies of a
non-empty one-manifold in place. -/
theorem every_braiding_self_ne_id (B : BraidedCategory CompactOrientedCurve)
    (X : CompactOrientedCurve) [Nonempty X.carrier] :
    (symmetricCategory.exchange X X).hom ≠ 𝟙 (X.sum X) ∧
      (B.braiding X X).hom ≠ 𝟙 (X ⊗ X) :=
  ⟨braiding_self_ne_id X, fun h => by
    obtain ⟨x⟩ := (inferInstance : Nonempty X.carrier)
    exact FurtherTheory.braiding_not_joins_of_naturality B (V := cylinder (X.sum X)) h.symm x x
      (CylinderSanity.joined_inEnd_outEnd (X.sum X) (Sum.inl x))⟩

open OpenClosedTFT in
/-- As in (3.18), (3.19) and (3.21): to every bijection of the circles and of the intervals of two
sequences belongs the class of a diffeomorphism carrying the components that way; composites belong
to the products, and the exchange of two blocks is the braiding. -/
theorem exists_permutation_braiding :
    ∃ P : ∀ v w : OpenClosedWord, (Circles v.seq ≃ Circles w.seq) →
        (Intervals v.seq ≃ Intervals w.seq) → (v.toCurve ⟶ w.toCurve),
      (∀ v w σ τ, ∃ (φ : v.toCurve.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ w.toCurve.carrier)
          (hφ : v.toCurve.orientation.Preserves w.toCurve.orientation φ),
          P v w σ τ = Hom.ofDiffeo φ hφ ∧
            (CurvePieces.ofSeq v.seq).Carries (CurvePieces.ofSeq w.seq) φ σ τ) ∧
      (∀ u v w σ τ σ' τ', P u v σ τ ≫ P v w σ' τ' = P u w (σ.trans σ') (τ.trans τ')) ∧
      ∀ v w, P (v ⊗ w) (w ⊗ v)
          ((Circles.append v.seq w.seq).trans ((_root_.Equiv.sumComm _ _).trans
            (Circles.append w.seq v.seq).symm))
          ((Intervals.append v.seq w.seq).trans ((_root_.Equiv.sumComm _ _).trans
            (Intervals.append w.seq v.seq).symm)) =
        (OpenClosedWord.tensorIso v w).inv ≫ (β_ v.toCurve w.toCurve).hom ≫
          (OpenClosedWord.tensorIso w v).hom := by
  obtain ⟨P, h1, -, h3, h4⟩ := OpenClosedWord.WordSanity.exists_permutation_family
  exact ⟨fun v w σ τ => OpenClosedWord.forget.map (P v w σ τ), h1,
    fun u v w σ τ σ' τ' => ((OpenClosedWord.forget.map_comp _ _).symm).trans
      (congrArg _ (h3 u v w σ τ σ' τ')),
    fun v w => (congrArg _ (h4 v w)).trans (forget_carries_braiding v w)⟩

end CompactOrientedCurve.SymmetricSanity

end
