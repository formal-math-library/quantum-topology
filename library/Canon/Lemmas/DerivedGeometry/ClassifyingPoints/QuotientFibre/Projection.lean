import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre
import Canon.Lemmas.DerivedGeometry.QuotientStackEquivalence
import Canon.Lemmas.DerivedGeometry.Sieves.SliceIdentity
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.UniversalMapUnique

/-!
# The quotient stack of an action on a functor of points

Let `G = Spec H` act on a functor of points `F` and let `Z` be the stack of the quotient prestack
`[F/G]`.  Then `Z` is the quotient stack of a prestack that receives the points of `F`.  If the
loops of `pt/G` at the trivial torsor are `G`, this prestack is the stack of `F`.

## Main results

* `DerivedGeometry.exists_equivalence_pointFibreProduct`: two models of the fibre at a point.
* `DerivedGeometry.exists_isQuotientStack_of_action`: the quotient stack of an action.
* `DerivedGeometry.exists_isEquivalence_basePointFibre_of_action`: the stack of `F` as the fibre at
  the base point.
* `DerivedGeometry.isQuotientStack_of_action`: the projection from the stack of `F`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat
open InfinityCat.LeftLocalization InfinityCat.mappingFibration InfinityCat.CatTransfer

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- The strict fibre over the arrows out of a point maps by an equivalence to the fibre product
with the objects under the point. -/
theorem exists_equivalence_pointFibreProduct {S W : Over (animatedAlgebras k)}
    (hS : leftFibrations S.hom) (φ : W ⟶ S) (hφ : leftFibrations φ.left) (v : S.left _⦋0⦌) :
    ∃ e : pullback φ.left (sliceEnd v) ⟶ (pointFibreProduct φ.left v : SSet.{u + 1}),
      InfinityCat.IsEquivalence e ∧
      e ≫ (pointFibreProduct φ.left v).ι ≫ CartesianMonoidalCategory.fst _ _ =
        pullback.fst _ _ := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory S.left := quasicategory_of_leftFibrations hS
  have : Quasicategory W.left := quasicategory_of_leftFibrations hφ
  let σ := sliceEnd v
  let τ := altSlice.forget (SSet.const v : Δ[0] ⟶ S.left)
  have hσ : leftFibrations σ := leftFibrations_sliceEnd v
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  obtain ⟨s₀, hs₀, hs₀v⟩ := exists_slice_vertex v
  have hid := isStronglyInitial_identityArrow v
  obtain ⟨g, hg, hgv⟩ := leftFibrations.exists_map_of_isStronglyInitial hτ σ hid s₀
    (hs₀v.trans (sliceEnd_identityArrow v).symm)
  have hge : InfinityCat.IsEquivalence g := leftFibrations.isEquivalence_of_isStronglyInitial
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hS)
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ hS) g
    (by rw [reassoc_of% hg]) hid (hgv.symm ▸ hs₀)
  let top : pullback φ.left σ ⟶ pullback φ.left τ :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
      (by rw [Category.assoc, hg, pullback.condition])
  have sq : IsPullback top (pullback.snd φ.left σ) (pullback.snd φ.left τ) g := by
    refine IsPullback.of_right (h₁₂ := pullback.fst φ.left τ) (h₂₂ := τ) (v₁₃ := φ.left) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback φ.left τ)
    rw [pullback.lift_fst, hg]
    exact IsPullback.of_hasPullback φ.left σ
  have hsnd : leftFibrations (pullback.snd φ.left τ) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) φ.left τ hφ
  have := quasicategory_of_leftFibrations hτ
  have := quasicategory_of_leftFibrations hsnd
  obtain ⟨-, -, G, -, hG⟩ := id hge
  have htop := ((leftFibrations.isCoCartesianFibration hsnd).exists_isEquivalence_lift_of_isPullback
    sq hge hG.symm).1
  let i := (isPullback_fibreProduct φ.left τ).isoPullback
  have : Quasicategory (DerivedGeometry.fibreProduct φ.left τ : SSet.{u + 1}) :=
    quasicategory_of_leftFibrations (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (leftFibrations_of_trivialFibrations (trivialFibrations_of_isIso i.hom)) hsnd)
  refine ⟨top ≫ i.inv, htop.comp (isEquivalence_of_isIso_map i.inv), ?_⟩
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (top ≫ ·) (IsPullback.isoPullback_inv_fst _)).trans ?_
  exact pullback.lift_fst _ _ _

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {A : ActedFunctor (affineGroupFunctor k H)}

/-- The fibre over the trivial torsor of a quotient stack fibred over the classifying stack, as its
fibre at the base point, receives the points of the functor over the atlas. -/
theorem exists_isEquivalence_quotientFibre {BG W : Over (animatedAlgebras k)}
    {η : classifyingPoints k H ⟶ BG} (hBG : leftFibrations BG.hom)
    {η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W} (φ : W ⟶ BG)
    (hφ : leftFibrations φ.left)
    (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left) :
    ∃ e : Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
        sliceEnd (torsorVertex H η) ≫ BG.hom) ⟶ basePointFibre φ (torsorVertex H η),
      InfinityCat.IsEquivalence e.left ∧
        quotientFibreMap η η' φ hfac ≫ e ≫ basePointFibre.fst φ _ =
          ClassicalPrestack.animatedPointsMap A.atlas ≫ η' := by
  let v := torsorVertex H η
  obtain ⟨E, hE, hEfst⟩ := exists_equivalence_pointFibreProduct hBG φ hφ v
  refine ⟨Over.homMk E ?_, hE, Over.OverMorphism.ext ?_⟩
  · change E ≫ (pointFibreProduct φ.left v).ι ≫ CartesianMonoidalCategory.fst _ _ ≫ W.hom = _
    rw [← Category.assoc _ _ W.hom, ← Category.assoc E, hEfst, ← Over.w φ, pullback.condition_assoc]
    rfl
  · refine (congrArg ((quotientFibreMap η η' φ hfac).left ≫ ·) hEfst).trans ?_
    exact pullback.lift_fst _ _ _

variable (A)

/-- **The quotient stack of an action.**  The stack of the quotient prestack of an action on a
functor of points is the quotient stack of a prestack that receives the points of the functor. -/
theorem exists_isQuotientStack_of_action {Z : Prestack k}
    {ηZ : (ClassicalPrestack.quotient A).animatedPoints ⟶ Z.obj}
    (hZ : IsUniversalMapTo IsDerivedStack ηZ) :
    ∃ (X : Prestack k) (ηX : (ClassicalPrestack.ofFunctor A.space).animatedPoints ⟶ X.obj)
      (q : X ⟶ Z), IsQuotientStack k H q ∧
        AreNaturallyEquivalentOver Z.obj.hom (ηX ≫ q.hom).left
          (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηZ).left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨S, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  obtain ⟨W, φ, e, η', hφ, he, hη', hfac, hee⟩ := exists_quotientModel η ηZ hη.2.1 hZ
  obtain ⟨E, hE, hc⟩ := exists_isEquivalence_quotientFibre hη.1 φ hφ hfac
  have : Quasicategory S.left := quasicategory_of_leftFibrations hη.1
  have hσ : leftFibrations (sliceEnd (torsorVertex H η)) := leftFibrations_sliceEnd _
  let P : Prestack k := ⟨Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
    sliceEnd (torsorVertex H η) ≫ S.hom), MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp
      _ _ (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hφ)
      (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ hη.1)⟩
  let q' : P.obj ⟶ W := E ≫ basePointFibre.fst φ _
  have := quasicategory_of_leftFibrations P.property
  have := quasicategory_of_leftFibrations hZ.1
  have := quasicategory_of_leftFibrations hη'.1
  have := hZ.1.innerFibration
  have := hη'.1.innerFibration
  have hZc : IsCoCartesianFibration Z.obj.hom := hZ.1.isCoCartesianFibration
  have hWc : IsCoCartesianFibration W.hom := hη'.1.isCoCartesianFibration
  obtain ⟨-, g, hg, hge, heg⟩ := id he
  let g' : W ⟶ Z.obj := Over.homMk g hg
  obtain ⟨e', he', hq'⟩ := exists_isEquivalence_basePointFibre hη.1 hη'.1 (q := q' ≫ g') hE rfl
    (𝟙 P.obj) e (isEquivalence_of_isIso_map (𝟙 _)) he.isEquivalence (by
      have h := areNaturallyEquivalentOver_comp_left q'.left heg
      exact areNaturallyEquivalentOver_symm hWc h)
  refine ⟨P, quotientFibreMap η η' φ hfac, ObjectProperty.homMk (q' ≫ g'),
    ⟨hZ.2.1, ⟨S, hη.1⟩, η, e ≫ φ, e', hη, he', hq'⟩, ?_⟩
  have h₁ := areNaturallyEquivalentOver_comp_left
    (ClassicalPrestack.animatedPointsMap A.atlas).left
    (areNaturallyEquivalentOver_comp_right (r := Z.obj.hom) g hg hee)
  have h₂ := areNaturallyEquivalentOver_comp_left
    ((ClassicalPrestack.animatedPointsMap A.atlas).left ≫ ηZ.left) hge
  have h₃ : (quotientFibreMap η η' φ hfac).left ≫ q'.left ≫ g =
      (ClassicalPrestack.animatedPointsMap A.atlas).left ≫ η'.left ≫ g := by
    rw [← Category.assoc, show (quotientFibreMap η η' φ hfac).left ≫ q'.left = _ from
      congrArg (fun m => Over.Hom.left m) hc]
    exact Category.assoc _ _ _
  refine areNaturallyEquivalentOver_symm hZc (areNaturallyEquivalentOver_trans hZc
    ((congrArg (fun m => AreNaturallyEquivalentOver Z.obj.hom m _)
      (Category.comp_id _)).mp h₂) ?_)
  exact (congrArg₂ (AreNaturallyEquivalentOver Z.obj.hom) (by simp) h₃.symm).mp h₁

/-- **The stack of a functor with an action is the fibre of the quotient stack at the base point.**
If the loops of the classifying stack at the trivial torsor are the group, and maps relative to the
arrows out of it into derived stacks form derived stacks, the quotient stack maps to the classifying
stack by the projection, and a map from the stack of the functor that extends the atlas is the
projection from the fibre at the trivial torsor. -/
theorem exists_isEquivalence_basePointFibre_of_action {BG : Over (animatedAlgebras k)}
    {η : classifyingPoints k H ⟶ BG} (hη : IsUniversalMapTo IsDerivedStack η)
    (hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H η))) V))
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.left) ≫
        arrowSource BG.left) ((torsorArrows η).app _ (universalPair R)))
    {X Z : Over (animatedAlgebras k)}
    {ηX : (ClassicalPrestack.ofFunctor A.space).animatedPoints ⟶ X}
    {ηZ : (ClassicalPrestack.quotient A).animatedPoints ⟶ Z}
    (hX : IsUniversalMapTo IsDerivedStack ηX) (hZ : IsUniversalMapTo IsDerivedStack ηZ) (q : X ⟶ Z)
    (hq : AreNaturallyEquivalentOver Z.hom (ηX ≫ q).left
      (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηZ).left) :
    ∃ f : Z ⟶ BG, AreNaturallyEquivalentOver BG.hom (ηZ ≫ f).left
        (ClassicalPrestack.animatedPointsMap A.projection ≫ η).left ∧
      ∃ e : X ⟶ basePointFibre f (η.left.app _ (trivialTorsor k H)),
        InfinityCat.IsEquivalence e.left ∧ e ≫ basePointFibre.fst f _ = q := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨W, φ, e, η', hφ, he, hη', hfac, hee⟩ := exists_quotientModel η ηZ hη.2.1 hZ
  obtain ⟨E, hE, hc⟩ := exists_isEquivalence_quotientFibre hη.1 φ hφ hfac
  have hP := isUniversalMapTo_quotientFibreMap η φ hfac hη.2.1 hη' hφ
    (isStronglyInitial_ofAlgebraFunctor_ground k) hM hloop
  obtain ⟨a, ha, hae⟩ := hX.exists_isEquivalenceOver hP
  have := quasicategory_of_leftFibrations hη'.1
  have := quasicategory_of_leftFibrations hP.1
  have := quasicategory_of_leftFibrations hX.1
  have := quasicategory_of_leftFibrations hZ.1
  have := hη'.1.innerFibration
  have := hη.1.innerFibration
  have hW : IsCoCartesianFibration W.hom := hη'.1.isCoCartesianFibration
  refine ⟨e ≫ φ, ?_, exists_isEquivalence_basePointFibre hη.1 hη'.1 hE rfl a e ha.isEquivalence
    he.isEquivalence (hX.areNaturallyEquivalentOver hη'.1 hη'.2.1 ?_)⟩
  · have h := areNaturallyEquivalentOver_comp_right (r := BG.hom) φ.left (Over.w φ) hee
    rw [hfac] at h
    exact h
  have h₁ := areNaturallyEquivalentOver_comp_right (r := W.hom) (E ≫ basePointFibre.fst φ _).left
    (Over.w _) hae
  have h₂ := areNaturallyEquivalentOver_comp_right (r := W.hom) e.left (Over.w e) hq
  have h₃ := areNaturallyEquivalentOver_comp_left (ClassicalPrestack.animatedPointsMap A.atlas).left
    hee
  have h₄ : (quotientFibreMap η η' φ hfac).left ≫ (E ≫ basePointFibre.fst φ _).left =
      (ClassicalPrestack.animatedPointsMap A.atlas).left ≫ η'.left :=
    congrArg (fun m => Over.Hom.left m) hc
  rw [h₄] at h₁
  exact areNaturallyEquivalentOver_trans hW h₁
    (areNaturallyEquivalentOver_trans hW (areNaturallyEquivalentOver_symm hW h₃)
      (areNaturallyEquivalentOver_symm hW h₂))

/-- **The projection to the quotient stack of an action.**  If the loops of the classifying stack
at the trivial torsor are the group, and maps relative to the arrows out of it into derived stacks
form derived stacks, the map from the stack of a functor with an action to the stack of its quotient
prestack is the projection to a quotient stack. -/
theorem isQuotientStack_of_action {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η)
    (hM : ∀ V : Over (animatedAlgebras k), IsDerivedStack V →
      IsDerivedStack (relativeMaps (Over.mk (sliceEnd (torsorVertex H η))) V))
    (hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left) ((torsorArrows η).app _ (universalPair R)))
    {X Z : Prestack k}
    {ηX : (ClassicalPrestack.ofFunctor A.space).animatedPoints ⟶ X.obj}
    {ηZ : (ClassicalPrestack.quotient A).animatedPoints ⟶ Z.obj}
    (hX : IsUniversalMapTo IsDerivedStack ηX) (hZ : IsUniversalMapTo IsDerivedStack ηZ) (q : X ⟶ Z)
    (hq : AreNaturallyEquivalentOver Z.obj.hom (ηX ≫ q.hom).left
      (ClassicalPrestack.animatedPointsMap A.atlas ≫ ηZ).left) : IsQuotientStack k H q := by
  obtain ⟨f, -, e, he, h⟩ :=
    exists_isEquivalence_basePointFibre_of_action A hη hM hloop hX hZ q.hom hq
  exact ⟨hZ.2.1, BG, η, f, e, hη, he, h⟩

end DerivedGeometry
