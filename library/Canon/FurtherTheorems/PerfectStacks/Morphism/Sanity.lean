import Canon.FurtherTheorems.PerfectStacks.Morphism
import Canon.DerivedGeometry.BaseChange
import Canon.DerivedGeometry.SimplicialPerfectStack.Sanity
import Canon.Lemmas.InfinityCat.GroupNerveLoops
import Canon.Models.FurtherNotions.PerfectStack.Equivalence

/-!
# Tests for perfect morphisms over an arbitrary ring

* `isPerfectMorphism_of_isAffineMorphism`: affine morphisms are perfect, whatever the target; in
  particular identities are, `isPerfectMorphism_id`.
* `isPerfectMorphism_fst`: base changes of perfect morphisms are perfect, and by
  `isPerfectMorphism_iff_fst` a morphism is perfect when its base changes to affines are.
* `isPerfectQC_of_isPerfectMorphism`: over an affine derived scheme the source of a perfect
  morphism is a perfect stack, and so it is over the point.
* `exists_isDerivedStack_not_isPerfectMorphism_toPoint`: the union of the open and closed points of
  `Spec` of a countable product of copies of `ℤ` is a derived stack with affine diagonal whose
  map to the point is no perfect morphism, though its identity is one.
* `isPerfectMorphism_of_isEmpty`: the empty prestack has perfect maps to all prestacks; these are
  not affine, by `not_isAffineMorphism_of_isEmpty`.
* `not_isPerfectMorphism_loopBase`: fibres are formed with paths in the target.  The point of a
  constant prestack with a loop is no perfect morphism, though its strict pullbacks to affine
  derived schemes are these schemes, by `isPullback_loopBase`.
* `isPerfectMorphism_of_dg`: over a `ℚ`-algebra perfect morphisms in the model of dg algebras are
  perfect, along equivalences of the sheaves on the fibres.
-/

namespace FurtherTheorems.PerfectStacks.MorphismSanity

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Affine derived schemes, the prestacks with an initial point, are perfect stacks over every
commutative ring. -/
theorem isPerfectQC_of_isStronglyInitial {U : Prestack k} {x : U.points _⦋0⦌}
    (hx : IsStronglyInitial x) : IsPerfectQC U := by
  have hL := FurtherTheory.QCAffine.isLocalizationAt_ofSimplicialAlgebraFunctor k
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations U.property
  obtain ⟨B, e, he⟩ := exists_isInvertibleEdge_of_isLocalizationAt hL (U.proj.app _ x)
  obtain ⟨f, hf, hfe⟩ := SSet.leftFibrations.exists_edge_to_of_invertible U.property x e.edge
    e.tgt_eq ((isInvertibleEdge_iff_edge e).1 he)
  obtain ⟨J⟩ := SSet.leftFibrations.isInvertibleEdge_of_map U.property (e := f)
    (hfe ▸ (isInvertibleEdge_iff_edge e).1 he)
  let y : (simplicialPointsOf U : SSet.{u + 1}) _⦋0⦌ := ⟨(U.points.δ 1 f, B), by
    refine (SSet.δ_naturality_apply U.proj 1 f).trans ?_
    rw [hfe]
    exact e.src_eq⟩
  have h := FurtherTheory.QCAffine.compactlyGenerated_qc
    (FurtherTheory.QCAffine.isEquivalence_qcEvaluation_of_isStronglyInitial_point hL U y
      (IsStronglyInitial.of_invStruct (hf.symm ▸ hx) J.invStructInv))
  exact FurtherNotions.isPerfectQC_of_isCompactlyGenerated (hasAffineDiagonal_of_isStronglyInitial hx)
    h.1 h.2

/-- Affine morphisms are perfect morphisms, whatever their target. -/
theorem isPerfectMorphism_of_isAffineMorphism {X Y : Prestack k} (f : X ⟶ Y)
    (hf : IsAffineMorphism (Hom.points f)) : IsPerfectMorphism f := fun A u => by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨x, hx⟩ := exists_isStronglyInitial_fibreProduct_id u
  obtain ⟨v, hv⟩ := hf.exists_isStronglyInitial_pullback
    (fibreProduct.leftFibrations_snd u (𝟙 Y)) hx
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_iff_of_iso
    (fibreProduct.isPullback_mapRight_snd u (𝟙 Y) f).isoPullback).2 ⟨v, hv⟩
  have h := isPerfectQC_of_isStronglyInitial (U := Prestack.fibreProduct u (f ≫ 𝟙 Y)) hw
  rwa [Category.comp_id] at h

/-- Every identity is a perfect morphism. -/
theorem isPerfectMorphism_id (Y : Prestack k) : IsPerfectMorphism (𝟙 Y) := fun _ u =>
  (exists_isStronglyInitial_fibreProduct_id u).elim fun _ h => isPerfectQC_of_isStronglyInitial h

/-- A base change of a perfect morphism is one. -/
theorem isPerfectMorphism_fst {X Y Y' : Prestack k} (f : X ⟶ Y) (g : Y' ⟶ Y)
    (hf : IsPerfectMorphism f) : IsPerfectMorphism (fibreProduct.fst g f) := fun A u =>
  (isPerfectQC_iff_of_isPointwiseEquivalence (isPointwiseEquivalence_of_isEquivalence _
    (FurtherTheory.isEquivalence_pasteFst u g f))).1 (hf A (u ≫ g))

/-- Over an affine derived scheme the source of a perfect morphism is a perfect stack. -/
theorem isPerfectQC_of_isPerfectMorphism {X : Prestack k} {A : (animatedAlgebras k) _⦋0⦌}
    (f : X ⟶ Spec A) (hf : IsPerfectMorphism f) : IsPerfectQC X :=
  (isPerfectQC_iff_of_isPointwiseEquivalence (isPointwiseEquivalence_of_rlp
    (pathFibreProduct.trivialFibrations_snd_id f.hom (Spec A).property))).1 (hf A (𝟙 _))

/-- A morphism is perfect exactly when its base changes to affine derived schemes are. -/
theorem isPerfectMorphism_iff_fst {X Y : Prestack k} (f : X ⟶ Y) :
    IsPerfectMorphism f ↔ ∀ (A : (animatedAlgebras k) _⦋0⦌) (u : Spec A ⟶ Y),
      IsPerfectMorphism (fibreProduct.fst u f) :=
  ⟨fun hf _ u => isPerfectMorphism_fst f u hf,
    fun h A u => isPerfectQC_of_isPerfectMorphism _ (h A u)⟩

/-- Over the point the source of a perfect morphism is a perfect stack: the ground ring is the
initial algebra. -/
theorem isPerfectQC_of_isPerfectMorphism_toPoint {X : Prestack k}
    (hX : IsPerfectMorphism (toPoint X)) : IsPerfectQC X := by
  have := animatedAlgebras.quasicategory k
  let A : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra k
  let u := toPoint (Spec A)
  have : IsIso (Limits.pullback.fst (point k).obj.hom (point k).obj.hom) :=
    inferInstanceAs (IsIso (Limits.pullback.fst (𝟙 (animatedAlgebras k : SSet.{u + 1})) (𝟙 _)))
  have he : trivialFibrations (SSet.VerticalPath.ends (point k).obj.hom) := by
    rw [← Category.comp_id (SSet.VerticalPath.ends (point k).obj.hom),
      ← IsIso.hom_inv_id (Limits.pullback.fst (point k).obj.hom (point k).obj.hom),
      ← Category.assoc, SSet.VerticalPath.ends_fst]
    exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
      (point k).property.rlp_monomorphisms_source (MorphismProperty.rlp_of_isIso _ _)
  have hA : trivialFibrations (InfinityCat.altSlice.forget
      (SSet.const A : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)) :=
    InfinityCat.HomInitial.trivialFibrations_forget
      (InfinityCat.IsStronglyInitial.isHomInitial animatedAlgebras.isStronglyInitial_ofAlgebra)
  have ht : trivialFibrations (Hom.points (fibreProduct.snd u (toPoint X))) :=
    MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u + 1}).rlp _ _
      (trivialFibrations_of_isPullback (IsPullback.of_hasPullback
        (InfinityCat.imagesOfPair u.hom (toPoint X).hom)
        (SSet.VerticalPath.ends (point k).obj.hom)).flip he)
      (trivialFibrations_of_isPullback (IsPullback.of_hasPullback
        (InfinityCat.altSlice.forget (SSet.const A : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k))
        X.proj) hA)
  exact (isPerfectQC_iff_of_isPointwiseEquivalence (isPointwiseEquivalence_of_rlp ht)).1 (hX A u)

/-- A derived stack with affine diagonal that is no perfect stack: its map to the point is no
perfect morphism, its identity is one. -/
theorem exists_isDerivedStack_not_isPerfectMorphism_toPoint :
    ∃ Y : Prestack (ℕ → ULift.{u} ℤ), IsDerivedStack Y.obj ∧ HasAffineDiagonal Y.proj ∧
      ¬ IsPerfectQC Y ∧ ¬ IsPerfectMorphism (toPoint Y) ∧ IsPerfectMorphism (𝟙 Y) := by
  obtain ⟨Y, hY, hd, hp⟩ :=
    SimplicialPerfectStackSanity.exists_isDerivedStack_hasAffineDiagonal_not_isPerfectQC
  exact ⟨Y, hY, hd, hp, fun h => hp (isPerfectQC_of_isPerfectMorphism_toPoint h),
    isPerfectMorphism_id Y⟩

/-- On the fibres of a perfect morphism over affine derived schemes the structure sheaf is
compact. -/
theorem isCardinalCompact_structureSheaf_fibre {X Y : Prestack k} {f : X ⟶ Y}
    (hf : IsPerfectMorphism f) {A : (animatedAlgebras k) _⦋0⦌} (u : Spec A ⟶ Y) :
    SSet.IsCardinalCompact Cardinal.aleph0.{u}
      (SimplicialModuleTuple.freeSheaf PUnit.{u + 1} (Prestack.fibreProduct u f)) :=
  SimplicialPerfectStackSanity.isCardinalCompact_structureSheaf k (hf A u)

/-- A prestack without points is perfect. -/
theorem isPerfectQC_of_isEmpty {Z : Prestack k} (hZ : ∀ n, IsEmpty (Z.points _⦋n⦌)) :
    IsPerfectQC Z := by
  let a : SimplicialPerfectStackSanity.emptyPrestack k ⟶ Z := ObjectProperty.homMk (Over.homMk
    { app := fun _ => ↾fun x => PEmpty.elim x
      naturality := fun _ _ _ => by ext x; exact PEmpty.elim x }
    (NatTrans.ext (funext fun _ => by ext x; exact PEmpty.elim x)))
  have : IsIso (Hom.points a) := by
    have (d : SimplexCategoryᵒᵖ) : IsIso ((Hom.points a).app d) :=
      (isIso_iff_bijective _).2
        ⟨fun x => PEmpty.elim x, fun z => ((hZ d.unop.len).false z).elim⟩
    exact NatIso.isIso_of_isIso_app _
  exact (isPerfectQC_iff_of_isPointwiseEquivalence (isPointwiseEquivalence_of_rlp
    (MorphismProperty.rlp_of_isIso _ (Hom.points a)))).1
      (SimplicialPerfectStackSanity.isPerfectQC_emptyPrestack k)

/-- Every map from a prestack without points is a perfect morphism. -/
theorem isPerfectMorphism_of_isEmpty {X Y : Prestack k} (f : X ⟶ Y)
    (hX : ∀ n, IsEmpty (X.points _⦋n⦌)) : IsPerfectMorphism f := fun _ u =>
  isPerfectQC_of_isEmpty fun n =>
    ⟨fun z => (hX n).false ((Hom.points (fibreProduct.snd u f)).app _ z)⟩

/-- Some perfect morphism is not affine: the map from the empty prestack to the point, whose fibre
over no ring is the spectrum of a ring, not even of the zero ring. -/
theorem exists_isPerfectMorphism_not_isAffineMorphism :
    ∃ X : Prestack k, IsPerfectMorphism (toPoint X) ∧
      ¬ IsAffineMorphism (Hom.points (toPoint X)) :=
  ⟨SimplicialPerfectStackSanity.emptyPrestack k,
    isPerfectMorphism_of_isEmpty _ fun _ => ⟨fun x => PEmpty.elim x⟩,
    fun h => (h (animatedAlgebras.ofAlgebra k)).elim fun c _ => PEmpty.elim c.1.1⟩

variable (k) in
/-- The constant prestack on a space with one point and one loop, of order two. -/
noncomputable def loopSpace : Prestack k :=
  ⟨Over.mk (Limits.pullback.fst (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj (ULift.{u + 1} ℤˣ))))),
    MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _
      (have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj (ULift.{u + 1} ℤˣ))
       InfinityFoundations.leftFibrations_toPoint _)⟩

variable (k) in
/-- Its point. -/
noncomputable def loopBase : point k ⟶ loopSpace k :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.lift (𝟙 _)
    (SSet.const (nerveEquiv.symm (SingleObj.star _))) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (Limits.pullback.lift_fst _ _ _))

/-- The strict pullback of the point of this space to an affine derived scheme is the scheme. -/
theorem isPullback_loopBase (A : (animatedAlgebras k) _⦋0⦌) :
    IsPullback (𝟙 (Spec A)) (toPoint (Spec A)) (toPoint (Spec A) ≫ loopBase k) (loopBase k) := by
  have hm : loopBase k ≫ toPoint (loopSpace k) = 𝟙 (point k) :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))
  have : Mono (loopBase k) := SplitMono.mono ⟨_, hm⟩
  simpa using (IsPullback.of_horiz_isIso (fst := 𝟙 (Spec A)) (snd := toPoint (Spec A))
    (f := toPoint (Spec A)) (g := 𝟙 _) ⟨by simp⟩).paste_vert (IsKernelPair.id_of_mono (loopBase k))

/-- Fibres are formed with paths in the target.  The map of the point to a space with a loop is no
perfect morphism: its fibres contain a copy of an affine derived scheme for every loop, and several
copies have no affine diagonal. -/
theorem not_isPerfectMorphism_loopBase : ¬ IsPerfectMorphism (loopBase k) := by
  intro h
  let A : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra k
  let G := ULift.{u + 1} ℤˣ
  let π : (loopSpace k).points ⟶ nerve (SingleObj G) := Limits.pullback.snd _ _
  let p : (nerve (SingleObj G)) _⦋0⦌ := nerveEquiv.symm (SingleObj.star G)
  let x : (Spec A).obj ⟶ (point k).obj := (toPoint (Spec A)).hom
  let f := (loopBase k).hom
  let H := pathFibreProduct.homotopy (x ≫ f) f ≫ π
  have hf : f.left ≫ π = SSet.const p := Limits.pullback.lift_snd _ _ _
  have hxf : (x ≫ f).left ≫ π = SSet.const p :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hf).trans (SSet.comp_const _ _))
  have h₀ : ι₀ ≫ H = SSet.const p := by
    rw [← Category.assoc, pathFibreProduct.ι₀_homotopy, Category.assoc, hxf, SSet.comp_const]
  have h₁ : ι₁ ≫ H = SSet.const p := by
    rw [← Category.assoc, pathFibreProduct.ι₁_homotopy, Category.assoc, hf, SSet.comp_const]
  have key (g : G) : ∃ z : (pathFibreProduct (x ≫ f) f).left _⦋0⦌,
      (pathFibreProduct (x ≫ f) f).hom.app _ z = A ∧ loopAt H z = g := by
    let s : (nerve (SingleObj G)) _⦋1⦌ :=
      ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g
    let K : (Spec A).points ⊗ Δ[1] ⟶ (loopSpace k).points :=
      Limits.pullback.lift (CartesianMonoidalCategory.fst _ _ ≫ (Spec A).proj)
        (CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm s)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hK : K ≫ (loopSpace k).obj.hom =
        CartesianMonoidalCategory.fst _ _ ≫ (Spec A).obj.hom := Limits.pullback.lift_fst _ _ _
    have hK' : K ≫ π = CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm s :=
      Limits.pullback.lift_snd _ _ _
    have hc (q : (Δ[1] : SSet.{u + 1}) _⦋0⦌) : (SSet.const q : (Spec A).points ⟶ _) ≫
        SSet.yonedaEquiv.symm s = SSet.const p :=
      (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
    have hext {a b : (Spec A).points ⟶ (loopSpace k).points}
        (h : a ≫ (loopSpace k).obj.hom = b ≫ (loopSpace k).obj.hom) (h' : a ≫ π = b ≫ π) : a = b :=
      Limits.pullback.hom_ext h h'
    let t := pathFibreProduct.ofPath (f := x ≫ f) (g := f) (𝟙 (Spec A).obj) x K hK
      (hext (by rw [Category.assoc, hK, ι₀_fst_assoc]; exact (Over.w (x ≫ f)).symm)
        (by rw [Category.assoc, hK', ι₀_snd_assoc, hc]; exact hxf.symm))
      (hext (by rw [Category.assoc, hK, ι₁_fst_assoc]; exact (Over.w (x ≫ f)).symm)
        (by rw [Category.assoc, hK', ι₁_snd_assoc, hc]; exact hxf.symm))
    have ht : t.left ▷ Δ[1] ≫ H = CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm s := by
      rw [← hK', ← pathFibreProduct.ofPath_homotopy (f := x ≫ f) (g := f) (𝟙 (Spec A).obj) x K hK,
        Category.assoc]
    exact ⟨t.left.app _ (Spec.identityPoint A),
      (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w t) (op ⦋0⦌)) _).trans
        (Spec.proj_identityPoint A),
      (loopAt_whiskerRight t.left H _).symm.trans
        ((congrArg (loopAt · _) ht).trans (loopAt_snd s _))⟩
  obtain ⟨z, hz, hz'⟩ := key 1
  obtain ⟨w, hw, hw'⟩ := key (ULift.up (-1))
  obtain ⟨y, ⟨e⟩, ⟨e'⟩⟩ := AffineMorphismSanity.exists_upperBound_of_hasAffineDiagonal
    (h A (toPoint (Spec A) ≫ loopBase k)).1 z w (hz.trans hw.symm)
  have := hz'.symm.trans ((loopAt_eq_of_edge h₀ h₁ e).trans
    ((loopAt_eq_of_edge h₀ h₁ e').symm.trans hw'))
  exact absurd (congrArg ULift.down this) (by decide)

/-- Over a `ℚ`-algebra: if on each fibre over an affine derived scheme the sheaves over simplicial
algebras are equivalent, with their tensor products, to those over dg algebras, then the perfect
morphisms of the dg model are perfect. -/
theorem isPerfectMorphism_of_dg [Algebra ℚ k] {X Y : Prestack k} (f : X ⟶ Y)
    (hE : ∀ (A : (animatedAlgebras k) _⦋0⦌) (u : Spec A ⟶ Y),
      ∃ E : (QCTensor (Prestack.fibreProduct u f) : SSet.{u + 1}) ⟶
        QCohTensor (Prestack.fibreProduct u f),
        InfinityCat.IsEquivalence E ∧ E ≫ qcohProj _ = qcProj _)
    (hf : FurtherTheory.IsPerfectMorphism f) : IsPerfectMorphism f := fun A u => by
  obtain ⟨E, hE, hp⟩ := hE A u
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have h := (FurtherTheory.compactlyGenerated_iff_of_isEquivalence
    (C := qcMonoidal (isCoCartesianFamily_simplicialModuleFamilyProj k) _)
    (D := ⟨_, qcohProj _, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) _⟩)
    hE hp).2 ⟨(hf A u).2.1, (hf A u).2.2.1⟩
  exact FurtherNotions.isPerfectQC_of_isCompactlyGenerated (hf A u).1 h.1 h.2

/-- The group of order two. -/
abbrev Two : Type (u + 1) := ULift.{u + 1} (Multiplicative (ZMod 2))

variable (k) in
/-- The constant prestack with one point, which has a loop of order two. -/
noncomputable def loopPrestack : Prestack k :=
  ⟨Over.mk (Limits.pullback.fst (stdSimplex.isTerminalObj₀.from (animatedAlgebras k))
      (stdSimplex.isTerminalObj₀.from (nerve (SingleObj Two.{u}) : SSet.{u + 1}))),
    MorphismProperty.pullback_fst
      (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _
      (have := HigherCat.kanComplex_nerve_of_groupoid (SingleObj Two.{u})
       InfinityFoundations.leftFibrations_toPoint _)⟩

variable (k) in
/-- Its point. -/
noncomputable def loopPoint : point k ⟶ loopPrestack k :=
  ObjectProperty.homMk (Over.homMk (Limits.pullback.lift (𝟙 _)
    (SSet.const (nerveEquiv.symm (SingleObj.star _)))
    (stdSimplex.isTerminalObj₀.hom_ext _ _)) (Limits.pullback.lift_fst _ _ _))

/-- The element of the group along which an edge of the classifying space runs. -/
def loopOf (x : (nerve (SingleObj Two.{u})) _⦋1⦌) : Two.{u} :=
  (x : ComposableArrows (SingleObj Two.{u}) 1).map' 0 1

/-- A triangle multiplies the loops of its edges. -/
theorem loopOf_δ_one (x : (nerve (SingleObj Two.{u})) _⦋2⦌) :
    loopOf ((nerve _).δ 1 x) = loopOf ((nerve _).δ 0 x) * loopOf ((nerve _).δ 2 x) :=
  (x : ComposableArrows (SingleObj Two.{u}) 2).map'_comp 0 1 2

/-- The element of the group along which the interval at a vertex runs. -/
def label {W : SSet.{u + 1}} (H : W ⊗ Δ[1] ⟶ nerve (SingleObj Two.{u})) (p : W _⦋0⦌) : Two.{u} :=
  loopOf (H.app (op ⦋1⦌) (W.σ 0 p, stdSimplex.objEquiv.symm (𝟙 _)))

/-- Faces of a pair of simplices, taken in each factor. -/
theorem δ_app_pair {W Z N : SSet.{u + 1}} (H : W ⊗ Z ⟶ N) {n : ℕ} (j : Fin (n + 2))
    {a : W _⦋n + 1⦌} {b : Z _⦋n + 1⦌} {a' : W _⦋n⦌} {b' : Z _⦋n⦌} (ha : W.δ j a = a')
    (hb : Z.δ j b = b') : N.δ j (H.app _ (a, b)) = H.app _ (a', b') := by
  subst ha hb
  exact (δ_naturality_apply H j (a, b)).symm

/-- Along an edge the label does not change, if both ends of the interval go to the point. -/
theorem label_eq {W : SSet.{u + 1}} (H : W ⊗ Δ[1] ⟶ nerve (SingleObj Two.{u}))
    (h₀ : ι₀ ≫ H = SSet.const (nerveEquiv.symm (SingleObj.star _)))
    (h₁ : ι₁ ≫ H = SSet.const (nerveEquiv.symm (SingleObj.star _)))
    {p z : W _⦋0⦌} (e : Edge p z) : label H p = label H z := by
  let I : SSet.{u + 1} := Δ[1]
  let i : I _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  let F : ComposableArrows (SingleObj Two.{u}) 2 := H.app (op ⦋2⦌) (W.σ 0 e.edge, I.σ 1 i)
  let G : ComposableArrows (SingleObj Two.{u}) 2 := H.app (op ⦋2⦌) (W.σ 1 e.edge, I.σ 0 i)
  have hF : (nerve _).δ 1 F = H.app (op ⦋1⦌) (e.edge, i) :=
    δ_app_pair H 1 (δ_comp_σ_succ_apply 0 e.edge) (δ_comp_σ_self_apply 1 i)
  have hG : (nerve _).δ 1 G = H.app (op ⦋1⦌) (e.edge, i) :=
    δ_app_pair H 1 (δ_comp_σ_self_apply 1 e.edge) (δ_comp_σ_succ_apply 0 i)
  have hF₂ : (nerve _).δ 2 F = H.app (op ⦋1⦌) (W.σ 0 p, i) :=
    δ_app_pair H 2 ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) Nat.zero_lt_one e.edge).trans
      (congrArg (W.σ 0) e.src_eq)) (δ_comp_σ_succ_apply 1 i)
  have hG₀ : (nerve _).δ 0 G = H.app (op ⦋1⦌) (W.σ 0 z, i) :=
    δ_app_pair H 0 ((δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e.edge).trans
      (congrArg (W.σ 0) e.tgt_eq)) (δ_comp_σ_self_apply 0 i)
  have e₁ : I.δ 0 (I.σ 1 i) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 1) : W ⟶ I).app (op ⦋1⦌) e.edge := by
    apply stdSimplex.objEquiv.injective
    ext j
    fin_cases j <;> rfl
  have e₀ : I.δ 2 (I.σ 0 i) =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : W ⟶ I).app (op ⦋1⦌) e.edge := by
    apply stdSimplex.objEquiv.injective
    ext j
    fin_cases j <;> rfl
  have hF₀ : (nerve _).δ 0 F = (SSet.const (nerveEquiv.symm (SingleObj.star Two.{u})) : W ⟶ _).app
      (op ⦋1⦌) e.edge :=
    (δ_app_pair H 0 (δ_comp_σ_self_apply 0 e.edge) e₁).trans
        (congrArg (fun f : W ⟶ _ => f.app (op ⦋1⦌) e.edge) h₁)
  have hG₂ : (nerve _).δ 2 G = (SSet.const (nerveEquiv.symm (SingleObj.star Two.{u})) : W ⟶ _).app
      (op ⦋1⦌) e.edge :=
    (δ_app_pair H 2 (δ_comp_σ_succ_apply 1 e.edge) e₀).trans
        (congrArg (fun f : W ⟶ _ => f.app (op ⦋1⦌) e.edge) h₀)
  have one : loopOf ((SSet.const (nerveEquiv.symm (SingleObj.star Two.{u})) : W ⟶ _).app
      (op ⦋1⦌) e.edge) = 1 := rfl
  have cF := loopOf_δ_one F
  have cG := loopOf_δ_one G
  rw [hF, hF₀, hF₂, one, one_mul] at cF
  rw [hG, hG₀, hG₂, one, mul_one] at cG
  exact cF.symm.trans cG

/-- The loops of the constant prestack. -/
noncomputable def loops : (loopPrestack k).points ⟶ nerve (SingleObj Two.{u}) :=
  Limits.pullback.snd _ _

theorem points_loopPoint_loops :
    Hom.points (loopPoint k) ≫ loops = SSet.const (nerveEquiv.symm (SingleObj.star Two.{u})) :=
  Limits.pullback.lift_snd _ _ _

/-- Fibres are formed with paths in the target: the point of a prestack with one point and a loop
of order two is no perfect morphism, though it is injective.  The points of its fibre over the point
carry a loop, so this fibre is two copies of the point and has no affine diagonal; without paths it
would be the point. -/
theorem mono_loopPoint_and_not_isPerfectMorphism :
    Mono (Hom.points (loopPoint k)) ∧ ¬ IsPerfectMorphism (loopPoint k) := by
  refine ⟨(SplitMono.mk (loopPrestack k).proj (Limits.pullback.lift_fst _ _ _)).mono, fun h => ?_⟩
  let A : (animatedAlgebras k) _⦋0⦌ := animatedAlgebras.ofAlgebra k
  let v : Spec A ⟶ loopPrestack k := toPoint (Spec A) ≫ loopPoint k
  let W : SSet.{u + 1} := (fibreProduct v (loopPoint k)).points
  let H : W ⊗ Δ[1] ⟶ nerve (SingleObj Two.{u}) :=
    pathFibreProduct.homotopy v.hom (loopPoint k).hom ≫ loops
  have h₀ : ι₀ ≫ H = SSet.const (nerveEquiv.symm (SingleObj.star _)) := by
    refine (congrArg (· ≫ loops) (PrestackFibreProductSanity.ι₀_homotopy v (loopPoint k))).trans ?_
    exact (congrArg (Hom.points (fibreProduct.fst v (loopPoint k) ≫ toPoint (Spec A)) ≫ ·)
      points_loopPoint_loops).trans (SSet.comp_const _ _)
  have h₁ : ι₁ ≫ H = SSet.const (nerveEquiv.symm (SingleObj.star _)) := by
    refine (congrArg (· ≫ loops) (PrestackFibreProductSanity.ι₁_homotopy v (loopPoint k))).trans ?_
    exact (congrArg (Hom.points (fibreProduct.snd v (loopPoint k)) ≫ ·)
      points_loopPoint_loops).trans (SSet.comp_const _ _)
  have hs (g : Two.{u}) : ∃ s : Spec A ⟶ fibreProduct v (loopPoint k),
      ∀ x : (Spec A).points _⦋0⦌, label H ((Hom.points s).app _ x) = g := by
    let E : (Δ[1] : SSet.{u + 1}) ⟶ nerve (SingleObj Two.{u}) :=
      yonedaEquiv.symm (ComposableArrows.mk₁ (X₀ := SingleObj.star Two.{u})
        (X₁ := SingleObj.star Two.{u}) g)
    have hE : E.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _)) =
        ComposableArrows.mk₁ (X₀ := SingleObj.star Two.{u}) (X₁ := SingleObj.star Two.{u}) g :=
      (SSet.yonedaEquiv (X := nerve (SingleObj Two.{u}))).apply_symm_apply _
    have hv : Hom.points v ≫ loops = SSet.const (nerveEquiv.symm (SingleObj.star Two.{u})) :=
      (congrArg (Hom.points (toPoint (Spec A)) ≫ ·) points_loopPoint_loops).trans
        (SSet.comp_const _ _)
    let G : (Spec A).points ⊗ Δ[1] ⟶ (loopPrestack k).points :=
      Limits.pullback.lift (CartesianMonoidalCategory.fst _ _ ≫ (Spec A).proj)
        (CartesianMonoidalCategory.snd _ _ ≫ E)
        (stdSimplex.isTerminalObj₀.hom_ext _ _)
    obtain ⟨s, ⟨-, -, hs⟩, -⟩ := PrestackFibreProductSanity.existsUnique_hom v (loopPoint k)
      (𝟙 (Spec A)) (toPoint (Spec A)) G (Limits.pullback.lift_fst _ _ _)
      (Limits.pullback.hom_ext
        (((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) (Limits.pullback.lift_fst _ _ _))).trans
          ((ι₀_fst_assoc _ _).trans (Over.w (𝟙 (Spec A) ≫ v).hom).symm))
        (((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) (Limits.pullback.lift_snd _ _ _))).trans
          (((ι₀_snd_assoc _ _).trans (SSet.const_comp _ _)).trans
            ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans hv.symm))))
      (Limits.pullback.hom_ext
        (((Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) (Limits.pullback.lift_fst _ _ _))).trans
          ((ι₁_fst_assoc _ _).trans (Over.w (toPoint (Spec A) ≫ loopPoint k).hom).symm))
        (((Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) (Limits.pullback.lift_snd _ _ _))).trans
          (((ι₁_snd_assoc _ _).trans (SSet.const_comp _ _)).trans
            ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans hv.symm))))
    refine ⟨s, fun x => ?_⟩
    have e : H.app (op ⦋1⦌) (W.σ 0 ((Hom.points s).app _ x), stdSimplex.objEquiv.symm (𝟙 _)) =
        E.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _)) := by
      rw [← σ_naturality_apply]
      exact (congrArg (fun f : (Spec A).points ⊗ Δ[1] ⟶ (loopPrestack k).points =>
        (f ≫ loops).app (op ⦋1⦌) ((Spec A).points.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _))) hs).trans
          (congrArg (fun f : (Spec A).points ⊗ Δ[1] ⟶ nerve (SingleObj Two.{u}) =>
            f.app (op ⦋1⦌) ((Spec A).points.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)))
              (Limits.pullback.lift_snd _ _ _))
    exact congrArg loopOf (e.trans hE)
  obtain ⟨s, hs₁⟩ := hs 1
  obtain ⟨t, ht⟩ := hs (ULift.up (Multiplicative.ofAdd 1))
  let x := Spec.identityPoint A
  have hp (r : Spec A ⟶ fibreProduct v (loopPoint k)) :
      (fibreProduct v (loopPoint k)).proj.app _ ((Hom.points r).app _ x) = (Spec A).proj.app _ x :=
    congrArg (fun f : (Spec A).points ⟶ animatedAlgebras k => f.app _ x) (Over.w r.hom)
  obtain ⟨z, ⟨a⟩, ⟨b⟩⟩ := AffineMorphismSanity.exists_upperBound_of_hasAffineDiagonal
    (h A v).1 _ _ ((hp s).trans (hp t).symm)
  have hne : (1 : Two.{u}) ≠ ULift.up (Multiplicative.ofAdd 1) := fun e =>
    absurd (congrArg (fun y : Two.{u} => Multiplicative.toAdd y.down) e) (by decide)
  exact hne ((hs₁ x).symm.trans ((label_eq H h₀ h₁ a).trans
    ((label_eq H h₀ h₁ b).symm.trans (ht x))))

end FurtherTheorems.PerfectStacks.MorphismSanity
