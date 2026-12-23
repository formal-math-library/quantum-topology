import Canon.Bridge.Proofs.InfinityCat.FibrewiseInd.StraightenedFamily
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.Existence
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorEvaluation
import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.Generation.ClosureImage
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.Proofs.FreeFunctorsPrecomposition
import Canon.Lemmas.InfinityCat.Proofs.JointlyConservativeGeneration

/-!
# Equivalences onto linear functors, recognised on free objects

Let `M₀` be a tensored infinity-category with an object `u₀` at which evaluation of linear
functors into `N` is an equivalence, and let linear adjunctions `Fᵢ ⊣ Gᵢ` join `M₀` with `M`,
with underlying functors that preserve small colimits.  The linear functors `Gᵢ ≫ x` are then
free objects for evaluation at the objects `Fᵢ u₀`.  When these evaluations are jointly
conservative they generate the colimit-preserving linear functors, and a conservative functor
preserving colimits into them is an equivalence once the transposes at them are invertible
(Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of Theorem 4.14).

## Main results

* `InfinityCat.IsLinearAdjunction.exists_invertible_transpose`: transposes are invertible when
  they are at the objects of the underlying infinity-category.
* `InfinityCat.mem_smallColimitClosure_freeLinearFunctors`: generation.
* `InfinityCat.isEquivalence_linearFunctors_of_free`: the criterion.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {A N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {s : N ⟶ A}

section Values

variable {M L : SSet.{u}} {r : M ⟶ A} {r' : L ⟶ A} {P : (M ⟶ N) → Prop} {Q : (L ⟶ N) → Prop}

/-- The value of linear functors at an object of the underlying infinity-category, in the target. -/
theorem linearFunctorsUnderlying_evalAt_ι (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    (linearFunctorsUnderlying p r s P ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m) ≫ (tensoredUnderlying p s).ι =
      (linearFunctorsOn p r s P).ι ≫ SSet.evalAt N m.1 := by
  rw [restrictToFibre_evalAt, comp_evalAt]

/-- The value of a restriction at an object is the value at its image. -/
theorem linearRestriction_evalAt {F : M ⟶ L} (hF : IsLinearFunctor p r r' F)
    (hPQ : ∀ G : L ⟶ N, IsLinearFunctor p r' s G → Q G → P (F ≫ G))
    (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    linearRestriction hF hPQ ≫ linearFunctorsUnderlying p r s P ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m =
      linearFunctorsUnderlying p r' s Q ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) (hF.underlying.app _ m) := by
  rw [← cancel_mono (tensoredUnderlying p s).ι, Category.assoc,
    linearFunctorsUnderlying_evalAt_ι, linearFunctorsUnderlying_evalAt_ι,
    linearRestriction_ι_assoc, SSet.pre_app_comp_evalAt]
  rfl

end Values

/-- The counit of restrictions between subcomplexes of sections is precomposition with the
counit. -/
theorem Adjunction.IsOver.restrictionOfEq_counit_ι {B E : SSet.{u}} {π : E ⟶ B}
    {M₀ N₀ : SSet.QCat.{u}} {m₀ : M₀.obj ⟶ B} {n₀ : N₀.obj ⟶ B} {F : M₀ ⟶ N₀} {G : N₀ ⟶ M₀}
    {adj : Adjunction F G} [InnerFibration π] {P : (M₀.obj ⟶ E) → Prop}
    {Q : (N₀.obj ⟶ E) → Prop} (hadj : adj.IsOver m₀ n₀)
    (hF : ∀ H, H ≫ π = n₀ → Q H → P (F.hom ≫ H))
    (hG : ∀ H, H ≫ π = m₀ → P H → Q (G.hom ≫ H))
    {U : ((ihom M₀.obj).obj E).Subcomplex} {V : ((ihom N₀.obj).obj E).Subcomplex}
    [Quasicategory (U : SSet.{u})] [Quasicategory (V : SSet.{u})]
    (hU : U = sectionsWith π m₀ P) (hV : V = sectionsWith π n₀ Q)
    (a : Subcomplex.range (V.ι ≫ (MonoidalClosed.pre F.hom).app E) ≤ U)
    (b : Subcomplex.range (U.ι ≫ (MonoidalClosed.pre G.hom).app E) ≤ V) :
    (hadj.restrictionOfEq hF hG hU hV a b).counit ≫ V.ι =
      (V.ι ▷ Δ[1]) ≫ precompTransformation E adj.counit := by
  subst hU hV
  rfl

/-- **Transposes.**  An edge `ν : x ⟶ G a` has a transpose `t : F x ⟶ a`, the composite of its
image with the counit, through which it factors along the universal arrow of the unit at `x`. -/
theorem Adjunction.exists_transpose {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) {x : C.obj _⦋0⦌} {a : D.obj _⦋0⦌} (ν : Edge x (G.hom.app _ a)) :
    ∃ η : Edge x (G.hom.app _ (F.hom.app _ x)), IsUniversalArrow G.hom η ∧
      ∃ t : Edge (F.hom.app _ x) a,
        HomotopyCategory.homMk t.toTruncated = HomotopyCategory.homMk (ν.map F.hom).toTruncated ≫
          HomotopyCategory.homMk (TwoCells.componentEdge (f := G ≫ F) (g := 𝟙 D) adj.counit
            adj.ι₀_counit adj.ι₁_counit a).toTruncated ∧
        HomotopyCategory.homMk η.toTruncated ≫ HomotopyCategory.homMk (t.map G.hom).toTruncated =
          HomotopyCategory.homMk ν.toTruncated := by
  have := C.property
  have := D.property
  obtain ⟨η, hη, hηu⟩ := adj.isUnitTransformation.2.2 x
  let adjH := adj.homotopyCategoryAdjunction
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq ((HoCat.functor F).map
      (HomotopyCategory.homMk ν.toTruncated) ≫ adjH.counit.app (HomotopyCategory.mk a))
  refine ⟨η, hηu, t, ht, ?_⟩
  have h₀ : HomotopyCategory.homMk η.toTruncated = adjH.unit.app (HomotopyCategory.mk x) :=
    congrArg (fun e => HomotopyCategory.homMk e) (Truncated.Edge.ext hη)
  rw [h₀]
  refine (congrArg (_ ≫ ·) (congrArg (HoCat.functor G).map ht)).trans ?_
  refine (adjH.homEquiv_unit _ _ _).symm.trans ?_
  exact (congrArg (adjH.homEquiv _ _) (adjH.homEquiv_counit _ _ _).symm).trans
    ((adjH.homEquiv _ _).apply_symm_apply _)

section Postcomposition

variable {C D E : SSet.{u}}

/-- The image of a transpose is invertible when the composite it is made of is. -/
theorem isIso_homMk_map_transpose {L : C ⟶ D} {Q : D ⟶ E} {X : C ⟶ E} (hX : L ≫ Q = X)
    {x y : C _⦋0⦌} {a : D _⦋0⦌} (ν : Edge x y) {ε : Edge (L.app _ y) a}
    {t : Edge (L.app _ x) a}
    (ht : HomotopyCategory.homMk t.toTruncated =
      HomotopyCategory.homMk (ν.map L).toTruncated ≫ HomotopyCategory.homMk ε.toTruncated)
    {w : Edge (X.app _ y) (Q.app _ a)} (hw : w.edge = Q.app _ ε.edge)
    (h : IsIso (HomotopyCategory.homMk (ν.map X).toTruncated ≫
      HomotopyCategory.homMk w.toTruncated)) :
    IsIso (HomotopyCategory.homMk (t.map Q).toTruncated) := by
  subst hX
  obtain rfl : w = ε.map Q := Edge.ext hw
  refine Eq.mpr (congrArg IsIso ?_) h
  exact (congrArg (mapHomotopyCategory ((truncation 2).map Q)).map ht).trans
    (Functor.map_comp _ _ _)

/-- A factorization along an edge stays one after a map. -/
theorem homMk_map_comp_map_eq {R : D ⟶ C} (Q : C ⟶ E) {c : C _⦋0⦌}
    {d a : D _⦋0⦌} {η : Edge c (R.app _ d)} {t : Edge d a} {ν : Edge c (R.app _ a)}
    (h : HomotopyCategory.homMk η.toTruncated ≫ HomotopyCategory.homMk (t.map R).toTruncated =
      HomotopyCategory.homMk ν.toTruncated) :
    HomotopyCategory.homMk (η.map Q).toTruncated ≫
        HomotopyCategory.homMk (t.map (R ≫ Q)).toTruncated =
      HomotopyCategory.homMk (ν.map Q).toTruncated :=
  ((mapHomotopyCategory ((truncation 2).map Q)).map_comp _ _).symm.trans
    (congrArg (mapHomotopyCategory ((truncation 2).map Q)).map h)

/-- A universal arrow for `R` gives, at any object equivalent to the value at its source of an
equivalence `Q`, a free object for `R ≫ Q`. -/
theorem exists_bijective_homMk_of_isEquivalence [Quasicategory C] [Quasicategory D]
    [Quasicategory E] {R : D ⟶ C} {Q : C ⟶ E} (hQ : IsEquivalence Q)
    {q : D ⟶ E} (hq : R ≫ Q = q) {c : C _⦋0⦌} {d : D _⦋0⦌} {η : Edge c (R.app _ d)}
    (hη : IsUniversalArrow R η) {z : E _⦋0⦌} {j : Edge z (Q.app _ c)}
    (hj : IsInvertibleEdge j) :
    ∃ e : Edge z (q.app _ d), ∀ y : D _⦋0⦌,
      Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶
          HomotopyCategory.mk y =>
        HomotopyCategory.homMk e.toTruncated ≫
          (mapHomotopyCategory ((truncation 2).map q)).map g := by
  subst hq
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk j.toTruncated ≫
    HomotopyCategory.homMk (η.map Q).toTruncated)
  exact ⟨e', fun y => ((hη.map_of_isEquivalence hQ).comp_left hj he'.symm).bijective_homMk y⟩

end Postcomposition

variable {M₀ M : SSet.QCat.{u}} {r₀ : M₀.obj ⟶ A} {r : M.obj ⟶ A} [InnerFibration s]
  {u₀ : (tensoredUnderlying p r₀ : SSet.{u}) _⦋0⦌}

/-- The component at `a` of the counit of restrictions, evaluated at an object, is the value of
`a` at the counit. -/
theorem IsLinearAdjunction.evalAt_counit_restriction (hN : IsLeftTensored p s) {F : M₀ ⟶ M}
    {G : M ⟶ M₀} {adj : Adjunction F G} (hadj : IsLinearAdjunction p r₀ r adj)
    {Q : (M.obj ⟶ N) → Prop}
    (hF : ∀ H, IsLinearFunctor p r s H → Q H → (fun _ => True) (F.hom ≫ H))
    (hG : ∀ H, IsLinearFunctor p r₀ s H → (fun _ => True) H → Q (G.hom ≫ H))
    (a : (linearFunctorsOn p r s Q : SSet.{u}) _⦋0⦌) (k : M.obj _⦋0⦌) :
    (SSet.evalAt N k).app _ ((linearFunctorsOn p r s Q).ι.app _
        (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫
          (hadj.restriction (P := fun _ => True) hF hG).counit))) =
      ((homVertexEquiv M.obj N).symm a.1).app _
        (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ adj.counit)) := by
  have hc : (hadj.restriction (s := s) (P := fun _ => True) hF hG).counit ≫
      (linearFunctorsOn p r s Q).ι =
        ((linearFunctorsOn p r s Q).ι ▷ Δ[1]) ≫ precompTransformation N adj.counit :=
    Adjunction.IsOver.restrictionOfEq_counit_ι _ _ _ _ _ _ _
  rw [← SSet.yonedaEquiv_comp _ (linearFunctorsOn p r s Q).ι, Category.assoc, hc,
    lift_whiskerRight_assoc, const_comp]
  have : Quasicategory N := hN.isIsofibration.1
  exact evalVertex_app_precompTransformation (E := ⟨N, this⟩) adj.counit _
    ((Equiv.apply_symm_apply _ _).symm) k

/-- **Transposes are invertible when their values are.**  For linear adjoints `F ⊣ G` and an edge
`ν : x ⟶ F ≫ a` of linear functors the transpose `G ≫ x ⟶ a` is invertible when the composites of
the values of `ν` at `G b` with the values of `a` at the counit are, for every object `b` of the
underlying infinity-category. -/
theorem IsLinearAdjunction.exists_invertible_transpose (hN : IsLeftTensored p s)
    (hM : IsCoCartesianFibration (r ≫ p)) {F : M₀ ⟶ M} {G : M ⟶ M₀} {adj : Adjunction F G}
    (hadj : IsLinearAdjunction p r₀ r adj) {Q : (M.obj ⟶ N) → Prop}
    (hG : ∀ H : M₀.obj ⟶ N, IsLinearFunctor p r₀ s H → Q (G.hom ≫ H))
    {x : (linearFunctorsOn p r₀ s (fun _ => True) : SSet.{u}) _⦋0⦌}
    {a : (linearFunctorsOn p r s Q : SSet.{u}) _⦋0⦌}
    (ν : Edge x ((linearRestriction (P := fun _ => True) hadj.1 fun _ _ _ => trivial).app _ a))
    (hν : ∀ b : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      ∀ w : Edge
        ((linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p s : SSet.{u}) (hadj.2.1.underlying.app _ b)).app _
          ((linearRestriction (P := fun _ => True) hadj.1 fun _ _ _ => trivial).app _ a))
        ((linearFunctorsUnderlying p r s Q ≫
          SSet.evalAt (tensoredUnderlying p s : SSet.{u}) b).app _ a),
      w.edge.1 = ((homVertexEquiv M.obj N).symm a.1).app _
          (SSet.yonedaEquiv (lift (SSet.const b.1) (𝟙 Δ[1]) ≫ adj.counit)) →
        haveI := hN.isCoCartesianFibration.1
        haveI := quasicategory_nDelta_one.{u}
        haveI : Quasicategory (tensoredUnderlying p s : SSet.{u}) := quasicategory_fibre _ _
        IsIso (HomotopyCategory.homMk (ν.map (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
            SSet.evalAt (tensoredUnderlying p s : SSet.{u})
              (hadj.2.1.underlying.app _ b))).toTruncated ≫
          HomotopyCategory.homMk w.toTruncated)) :
    ∃ η : Edge x ((linearRestriction (P := fun _ => True) hadj.1 fun _ _ _ => trivial).app _
        ((linearRestriction (P := Q) (Q := fun _ => True) hadj.2.1
          fun H hH _ => hG H hH).app _ x)),
      IsUniversalArrow (linearRestriction (P := fun _ => True) (Q := Q) hadj.1
          fun _ _ _ => trivial) η ∧
      ∃ t : Edge ((linearRestriction (P := Q) (Q := fun _ => True) hadj.2.1
          fun H hH _ => hG H hH).app _ x) a,
        IsInvertibleEdge t ∧
        HomotopyCategory.homMk η.toTruncated ≫ HomotopyCategory.homMk (t.map (linearRestriction
          (P := fun _ => True) (Q := Q) hadj.1 fun _ _ _ => trivial)).toTruncated =
          HomotopyCategory.homMk ν.toTruncated := by
  have := quasicategory_nDelta_one.{u}
  have := hN.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p s : SSet.{u}) := quasicategory_fibre _ _
  let aR := hadj.restriction (s := s) (P := fun _ => True) (Q := Q) (fun _ _ _ => trivial)
    fun H hH _ => hG H hH
  let R := linearRestriction (s := s) (P := fun _ => True) (Q := Q) hadj.1 fun _ _ _ => trivial
  let L := linearRestriction (s := s) (P := Q) (Q := fun _ => True) hadj.2.1
    fun H hH _ => hG H hH
  obtain ⟨η, hη, t, ht, heq⟩ := aR.exists_transpose ν
  refine ⟨η, hη, t, ?_, heq⟩
  refine isInvertibleEdge_of_map_linearFunctorsUnderlying hN hM t
    ((isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun b => ?_))
  let evb := linearFunctorsUnderlying p r s Q ≫
    SSet.evalAt (tensoredUnderlying p s : SSet.{u}) b
  let εt : Edge (L.app _ (R.app _ a)) a := TwoCells.componentEdge
    (f := (ObjectProperty.homMk R : linearFunctorsOnQCat p r s Q ⟶
      linearFunctorsOnQCat p r₀ s (fun _ => True)) ≫ (ObjectProperty.homMk L :
        linearFunctorsOnQCat p r₀ s (fun _ => True) ⟶ linearFunctorsOnQCat p r s Q))
    (g := 𝟙 (linearFunctorsOnQCat p r s Q)) aR.counit aR.ι₀_counit aR.ι₁_counit a
  have hL : L ≫ evb = linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) (hadj.2.1.underlying.app _ b) :=
    linearRestriction_evalAt _ _ b
  let w : Edge
      ((linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) (hadj.2.1.underlying.app _ b)).app _
        (R.app _ a)) (evb.app _ a) :=
    (εt.map evb).ofEq (congrArg (fun φ => φ.app _ (R.app _ a)) hL) rfl
  have hw : w.edge.1 = ((homVertexEquiv M.obj N).symm a.1).app _
      (SSet.yonedaEquiv (lift (SSet.const b.1) (𝟙 Δ[1]) ≫ adj.counit)) := by
    change ((evb ≫ (tensoredUnderlying p s).ι).app _ εt.edge) = _
    rw [linearFunctorsUnderlying_evalAt_ι, NatTrans.comp_app_apply]
    change (SSet.evalAt N b.1).app _ ((linearFunctorsOn p r s Q).ι.app _
      (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ aR.counit))) = _
    exact hadj.evalAt_counit_restriction hN _ _ a b.1
  exact (SSet.isInvertibleEdge_iff_isIso_homMk (t.map evb)).2
    (isIso_homMk_map_transpose hL ν ht (w := w) rfl (hν b w hw))

section Free

variable {ι : Type*} {F : ι → (M₀ ⟶ M)} {G : ι → (M ⟶ M₀)} {adj : ∀ i, Adjunction (F i) (G i)}
  (hadj : ∀ i, IsLinearAdjunction p r₀ r (adj i))
  (hev : IsEquivalence (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
    SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀))
  (hlin : ∀ i (H : M₀.obj ⟶ N), IsLinearFunctor p r₀ s H →
    ∃ h : IsLinearFunctor p r s ((G i).hom ≫ H), SSet.PreservesSmallColimits.{w} h.underlying)
  (hM : IsLeftTensored p r) (hN : IsPresentablyLeftTensored.{w} p s)

include hadj hev hlin hM hN

/-- **Free linear functors generate.**  If evaluation at the objects `Fᵢ u₀` is jointly
conservative, the colimit-preserving linear functors are generated under small colimits by the
composites `Gᵢ ≫ x`. -/
theorem mem_smallColimitClosure_freeLinearFunctors {κ : Type w} [Small.{u} κ] (e : κ → ι)
    (hcons : ∀ {a b : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌} (f : Edge a b),
      (∀ k, IsInvertibleEdge (f.map (cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u})
          ((hadj (e k)).1.underlying.app _ u₀)))) → IsInvertibleEdge f)
    (y : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌) :
    y ∈ Generation.smallColimitClosure.{w} (cocontinuousLinearFunctors.{w} p r s : SSet.{u})
      {d | ∃ i x, d = (linearRestriction (P := fun H => ∃ h : IsLinearFunctor p r s H,
        SSet.PreservesSmallColimits.{w} h.underlying) (Q := fun _ => True) (hadj i).2.1
          fun H hH _ => hlin i H hH).app _ x} := by
  obtain ⟨hqN, hpres⟩ := hN.2.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) :=
    quasicategory_linearFunctorsOn (p := p) (r := r) (s := s) fun H =>
      ∃ h : IsLinearFunctor p r s H, SSet.PreservesSmallColimits.{w} h.underlying
  have hcoc : IsCocomplete.{w} (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) :=
    fun K hK d => by
      obtain ⟨h, x, hd, hh, -⟩ := exists_isColimitCocone_cocontinuousLinearFunctors hM hN hK d
      obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := d) h x hd hh.1
      rw [← hc, ← hx] at hh
      exact ⟨c, hh.sset⟩
  let q (k : κ) : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) ⟶
      (tensoredUnderlying p s : SSet.{u}) :=
    cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) ((hadj (e k)).1.underlying.app _ u₀)
  refine mem_smallColimitClosure_of_jointlyConservative hcoc
    (fun _ => hpres.hasColimitsOfShape small_natNerve) q (fun k => ?_) hcons (fun k z => ?_) y
  · intro h x hh
    rw [← Category.assoc]
    exact (preservesSmallColimits_iff _).1 (preservesSmallColimits_evalAt hpres.1 _) _
      small_natNerve _ _ (preservesColimitsOfShape_cocontinuousLinearFunctorsUnderlying hM hN
        (L := natNerve.{u}) small_natNerve h x hh)
  · obtain ⟨x, j, hj⟩ := hev.exists_invertible_edge z
    let aR := (hadj (e k)).restriction (s := s) (P := fun _ => True)
      (Q := fun H => ∃ h : IsLinearFunctor p r s H, SSet.PreservesSmallColimits.{w} h.underlying)
      (fun _ _ _ => trivial) fun H hH _ => hlin (e k) H hH
    obtain ⟨η, -, hη⟩ := aR.isUnitTransformation.2.2 x
    have hq : linearRestriction (s := s) (P := fun _ => True) (Q := fun H =>
        ∃ h : IsLinearFunctor p r s H, SSet.PreservesSmallColimits.{w} h.underlying) (hadj (e k)).1
        (fun _ _ _ => trivial) ≫ linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀ = q k :=
      linearRestriction_evalAt _ _ u₀
    let η₀ : Edge x ((linearRestriction (s := s) (P := fun _ => True) (Q := fun H =>
        ∃ h : IsLinearFunctor p r s H, SSet.PreservesSmallColimits.{w} h.underlying) (hadj (e k)).1
        fun _ _ _ => trivial).app _ ((linearRestriction (s := s) (P := fun H =>
          ∃ h : IsLinearFunctor p r s H, SSet.PreservesSmallColimits.{w} h.underlying)
          (Q := fun _ => True) (hadj (e k)).2.1 fun H hH _ => hlin (e k) H hH).app _ x)) := η
    have hη' : IsUniversalArrow (linearRestriction (s := s) (P := fun _ => True)
        (Q := fun H => ∃ h : IsLinearFunctor p r s H,
          SSet.PreservesSmallColimits.{w} h.underlying) (hadj (e k)).1
        (fun _ _ _ => trivial)) η₀ := hη
    have hj' : IsInvertibleEdge j := (isInvertibleEdge_iff_edge j).2 hj
    obtain ⟨e', he'⟩ := exists_bijective_homMk_of_isEquivalence hev hq hη' hj'
    exact ⟨_, ⟨e k, x, rfl⟩, e', he'⟩

/-- **The criterion.**  A conservative functor `Φ` preserving small colimits into the
colimit-preserving linear functors out of `M` is an equivalence when evaluation at the `Fᵢ u₀`
is jointly conservative and every linear functor `x` out of `M₀` has, for every `i`, an object
`a` and an edge `ν : x ⟶ Fᵢ ≫ Φ a` whose value at `u₀` is universal and whose transposes are
invertible at all objects of the underlying infinity-category. -/
theorem isEquivalence_linearFunctors_of_free {X : SSet.{u}} [Quasicategory X]
    (Φ : X ⟶ (cocontinuousLinearFunctors.{w} p r s : SSet.{u})) (hX : IsCocomplete.{w} X)
    (hΦ : SSet.PreservesSmallColimits.{w} Φ) (hΦc : IsConservative Φ)
    {κ : Type w} [Small.{u} κ] (e : κ → ι)
    (hcons : ∀ {a b : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌} (f : Edge a b),
      (∀ k, IsInvertibleEdge (f.map (cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u})
          ((hadj (e k)).1.underlying.app _ u₀)))) → IsInvertibleEdge f)
    (htr : ∀ i (x : (linearFunctorsOn p r₀ s (fun _ => True) : SSet.{u}) _⦋0⦌),
      ∃ (a : X _⦋0⦌) (ν : Edge x ((linearRestriction (P := fun _ => True)
        (Q := fun H => ∃ h : IsLinearFunctor p r s H,
          SSet.PreservesSmallColimits.{w} h.underlying) (hadj i).1
        fun _ _ _ => trivial).app _ (Φ.app _ a))),
      IsUniversalArrow (d := a) ((Φ ≫ linearRestriction (s := s) (P := fun _ => True)
          (Q := fun H => ∃ h : IsLinearFunctor p r s H,
            SSet.PreservesSmallColimits.{w} h.underlying) (hadj i).1
          fun _ _ _ => trivial) ≫ linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀)
        (ν.map (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p s : SSet.{u}) u₀)) ∧
      ∀ b : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌,
      ∀ w : Edge
        ((linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p s : SSet.{u}) ((hadj i).2.1.underlying.app _ b)).app _
          ((linearRestriction (P := fun _ => True) (Q := fun H => ∃ h : IsLinearFunctor p r s H,
            SSet.PreservesSmallColimits.{w} h.underlying) (hadj i).1 fun _ _ _ => trivial).app _
            (Φ.app _ a)))
        ((cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
          SSet.evalAt (tensoredUnderlying p s : SSet.{u}) b).app _ (Φ.app _ a)),
      w.edge.1 = ((homVertexEquiv M.obj N).symm (Φ.app _ a).1).app _
          (SSet.yonedaEquiv (lift (SSet.const b.1) (𝟙 Δ[1]) ≫ (adj i).counit)) →
        haveI := hN.1.isCoCartesianFibration.1
        haveI := quasicategory_nDelta_one.{u}
        haveI : Quasicategory (tensoredUnderlying p s : SSet.{u}) := quasicategory_fibre _ _
        IsIso (HomotopyCategory.homMk (ν.map (linearFunctorsUnderlying p r₀ s (fun _ => True) ≫
            SSet.evalAt (tensoredUnderlying p s : SSet.{u})
              ((hadj i).2.1.underlying.app _ b))).toTruncated ≫
          HomotopyCategory.homMk w.toTruncated)) :
    IsEquivalence Φ := by
  have := quasicategory_nDelta_one.{u}
  have := hN.1.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p s : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) :=
    quasicategory_linearFunctorsOn (p := p) (r := r) (s := s) fun H =>
      ∃ h : IsLinearFunctor p r s H, SSet.PreservesSmallColimits.{w} h.underlying
  let S : Set (X _⦋0⦌) := {a | ∃ i x, ∃ t : Edge
    ((linearRestriction (P := fun H => ∃ h : IsLinearFunctor p r s H,
        SSet.PreservesSmallColimits.{w} h.underlying) (Q := fun _ => True) (hadj i).2.1
        fun H hH _ => hlin i H hH).app _ x)
      (Φ.app _ a), IsInvertibleEdge t ∧
    ∀ y, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap Φ a y)}
  have key : ∀ i x, ∃ a ∈ S, ∃ t : Edge
      ((linearRestriction (P := fun H => ∃ h : IsLinearFunctor p r s H,
        SSet.PreservesSmallColimits.{w} h.underlying) (Q := fun _ => True) (hadj i).2.1
        fun H hH _ => hlin i H hH).app _ x)
      (Φ.app _ a), IsInvertibleEdge t := fun i x => by
    obtain ⟨a, ν, hνu, hν⟩ := htr i x
    obtain ⟨η, hη, t, ht, heq⟩ := (hadj i).exists_invertible_transpose hN.1
      hM.isCoCartesianFibration (fun H hH => hlin i H hH) ν hν
    refine ⟨a, ⟨i, x, t, ht, fun y => isHomotopyEquivalence_mapSpaceMap_of_universalArrows
      (hη.map_of_isEquivalence hev) hνu ht ?_ y⟩, t, ht⟩
    exact homMk_map_comp_map_eq _ heq
  refine isEquivalence_of_isConservative_of_closure Φ hX hΦ hΦc S
    (fun a ⟨_, _, _, _, h⟩ => h) fun z => ?_
  refine Generation.forall_smallColimitClosure
    (P := Generation.smallColimitClosure.{w} _ _) (fun y hy => ?_)
    Generation.isReplete_smallColimitClosure
    Generation.isClosedUnderSmallColimits_smallColimitClosure
    (mem_smallColimitClosure_freeLinearFunctors hadj hev hlin hM hN e hcons z)
  obtain ⟨i, x, rfl⟩ := hy
  obtain ⟨a, ha, t, ht⟩ := key i x
  obtain ⟨I⟩ := ht.nonempty_invStruct
  exact Generation.isReplete_smallColimitClosure I.inv
    ⟨t, t, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩ (Generation.subset_smallColimitClosure ⟨a, ha, rfl⟩)

end Free

end InfinityCat
