import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.Mates
import Canon.Bridge.Proofs.DerivedGeometry.PerfectFromGenerators
import Canon.Lemmas.DerivedGeometry.ProperPushforward.TraceGeneration
import Canon.Lemmas.InfinityCat.Operators.TensorExact
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration

/-!
# Exterior products test the trace of a self-intersection

Let `p` and `q` be pullbacks of sheaves along the two projections of `T = X ×_Y X`, and `p'` right
adjoint to `p`.  When exterior products of dualisable sheaves detect zero objects on `T`, a map
`tr : p' N₀ ⟶ I` for which `f ↦ p' f ≫ tr` is bijective on every exterior product `q a ⊗ p b`,
`b` dualisable, is bijective at every sheaf: those products with dualisable factors are compact
generators, their shifts are again exterior products, and `p'` is exact and preserves coproducts
(Ben-Zvi, Francis and Nadler, Proposition 3.24).

## Main results

* `InfinityCat.Operators.bijective_trace_of_tensorProducts`: the statement for two functors.
* `DerivedGeometry.Prestack.bijective_trace_of_boxes`: the statement for `X ×_Y X`, with the
  hypothesis on `b` in the form used by `ProperPushforward.exists_diagonal_trace`.
-/

universe w u

open CategoryTheory Limits Pretriangulated SSet Simplicial MonoidalCategory InfinityFoundations
open InfinityCat.SymmetricMonoidalInfinityCategory
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace InfinityCat.Operators

variable {C D : SymmetricMonoidalInfinityCategory.{u}} [UnivLE.{w, u}]
  {F₁ F₂ : C.total ⟶ D.total} (h₁ : IsSymmetricMonoidalFunctor C D F₁)
  (h₂ : IsSymmetricMonoidalFunctor C D F₂)

/-- **A trace bijective on tensor products of images is bijective everywhere.**  Let `P` and `Q`
be two colimit preserving monoidal functors, the first with a right adjoint preserving colimits,
let dualisable objects of the target be compact and tensor products `P (m i) ⊗ Q (m j)` of images
of dualisable objects detect zero objects.  Then a trace on the right adjoint of `P` which is
bijective at every `Q a ⊗ P b`, `b` dualisable, is bijective at every object. -/
theorem bijective_trace_of_tensorProducts
    (hC : SSet.IsStableCategory (underlyingSSet C))
    (hcoC : SSet.IsCocomplete.{w} (underlyingSSet C))
    (hD : SSet.IsStableCategory (underlyingSSet D))
    (hcoD : SSet.IsCocomplete.{w} (underlyingSSet D))
    (hloc : LocallySmall.{w} (hoFunctor.obj (underlyingSSet D)))
    (hTD : ∀ T, D.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T)
    (hcpt : ∀ x : (underlyingSSet D) _⦋0⦌, IsDualisable D.proj x →
      SSet.IsCardinalCompact.{w} Cardinal.aleph0 x)
    (h₂c : SSet.PreservesSmallColimits.{w} (underlyingFunctor h₂).hom)
    {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor h₁) G)
    (hG : SSet.PreservesSmallColimits.{w} G.hom)
    {ι : Type w} (m : ι → Colours (isOperatorCategory_homotopyIndex C))
    (hm : ∀ i, ∃ d, Nonempty (ExactPairing (m i) d))
    (hdet : ∀ Z, (∀ i j, Subsingleton
      ((colourMap h₁).obj (m i) ⊗ (colourMap h₂).obj (m j) ⟶ Z)) → IsZero Z)
    {p' : Colours (isOperatorCategory_homotopyIndex D) ⥤
      Colours (isOperatorCategory_homotopyIndex C)}
    (adjp : colourMap h₁ ⊣ p') {N₀ : Colours (isOperatorCategory_homotopyIndex D)}
    {I : Colours (isOperatorCategory_homotopyIndex C)} (tr : p'.obj N₀ ⟶ I)
    (hbox : ∀ a b, (∃ d, Nonempty (ExactPairing b d)) → Function.Bijective
      fun f : (colourMap h₂).obj a ⊗ (colourMap h₁).obj b ⟶ N₀ => p'.map f ≫ tr)
    (N : Colours (isOperatorCategory_homotopyIndex D)) :
    Function.Bijective fun f : N ⟶ N₀ => p'.map f ≫ tr := by
  have := hC.quasicategory
  have := hD.quasicategory
  -- the triangulated homotopy categories
  let _ : HasShift (hoFunctor.obj (underlyingSSet C)) ℤ := suspensionHasShift hC
  let _ : HasShift (hoFunctor.obj (underlyingSSet D)) ℤ := suspensionHasShift hD
  let _ : Preadditive (hoFunctor.obj (underlyingSSet C)) := hoPreadditive hC
  let _ : Preadditive (hoFunctor.obj (underlyingSSet D)) := hoPreadditive hD
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := hasZeroObject_hoFunctor hD.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet C)) n).Additive :=
    additive_shiftFunctor_hoFunctor hC
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet D)) n).Additive :=
    additive_shiftFunctor_hoFunctor hD
  let φC := suspensionShiftIso hC
  let φD := suspensionShiftIso hD
  let _ : Pretriangulated (hoFunctor.obj (underlyingSSet C)) := cofiberPretriangulated hC φC
  let _ : Pretriangulated (hoFunctor.obj (underlyingSSet D)) := cofiberPretriangulated hD φD
  have : CategoryTheory.IsTriangulated (hoFunctor.obj (underlyingSSet D)) :=
    isTriangulated_of_isCofiberTriangle φD hD fun _ => Iff.rfl
  have : HasCoproducts.{w} (hoFunctor.obj (underlyingSSet D)) := DiscreteDiagram.hasCoproducts hcoD
  -- the two exact functors
  obtain ⟨_, -⟩ := exists_isTriangulated_of_preservesSmallColimits h₂c hD.exists_zero φC φD
    hC.exists_zero (hasColimitsOfShape_of_isCocomplete hcoC fun _ => inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  obtain ⟨_, hGt⟩ := exists_isTriangulated_of_preservesSmallColimits hG hC.exists_zero φD φC
    hD.exists_zero (hasColimitsOfShape_of_isCocomplete hcoD fun _ => inferInstance)
    (fun _ => Iff.rfl) fun _ => Iff.rfl
  let G₀ := (hoFunctor.map G.hom).toFunctor
  let Q₀ := (hoFunctor.map (underlyingFunctor h₂).hom).toFunctor
  have : ∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) G₀ :=
    DiscreteDiagram.preservesCoproducts G.hom hcoD
      fun S _ => (preservesSmallColimits_iff G.hom).1 hG _ fun _ => ‹Small.{w} S›
  -- the monoidal homotopy categories
  obtain ⟨_, _, _, _, _, _, _, L, _, hL, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete hcoD hTD hD.exists_zero φD fun _ => Iff.rfl
  have : L.IsEquivalence := hL ▸ isEquivalence_underlyingToColours D
  let LC : hoFunctor.obj (underlyingSSet C) ⥤ Colours (isOperatorCategory_homotopyIndex C) :=
    underlyingToColours C
  have : LC.IsEquivalence := isEquivalence_underlyingToColours C
  let p := colourMap h₁
  let q := colourMap h₂
  let e₁ : LC ⋙ p ≅ HoCat.functor (underlyingFunctor h₁) ⋙ L :=
    underlyingToColoursIso h₁ ≪≫ Functor.isoWhiskerLeft _ (eqToIso hL.symm)
  let e₂ : LC ⋙ q ≅ Q₀ ⋙ L :=
    underlyingToColoursIso h₂ ≪≫ Functor.isoWhiskerLeft _ (eqToIso hL.symm)
  -- comparison of the right adjoints
  let a₀ : HoCat.functor (underlyingFunctor h₁) ⊣ G₀ := adj.homotopyCategoryAdjunction
  let i₁ : LC ⋙ p ⋙ L.inv ≅ HoCat.functor (underlyingFunctor h₁) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ L.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _
  let a₁ : HoCat.functor (underlyingFunctor h₁) ⊣ (L ⋙ p') ⋙ LC.inv :=
    (LC.asEquivalence.toAdjunction.comp
      (adjp.comp L.asEquivalence.symm.toAdjunction)).ofNatIsoLeft i₁
  let κ : G₀ ⋙ LC ≅ L ⋙ p' :=
    Functor.isoWhiskerRight (a₀.rightAdjointUniq a₁) LC ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ LC.asEquivalence.counitIso ≪≫ Functor.rightUnitor _
  -- compact generators
  obtain ⟨v, hBi⟩ : ∃ v : ι × ι → (underlyingSSet D) _⦋0⦌, ∀ x,
      Nonempty (L.obj (hoObj (v x)) ≅ q.obj (m x.1) ⊗ p.obj (m x.2)) :=
    ⟨fun x => (L.objPreimage _).as.as, fun x => ⟨L.objObjPreimageIso _⟩⟩
  let B : ι × ι → hoFunctor.obj (underlyingSSet D) := fun x => hoObj (v x)
  have hB : ∀ x, SSet.IsCardinalCompact.{w} Cardinal.aleph0 (v x) := fun x => by
    obtain ⟨i⟩ := hBi x
    obtain ⟨d, ⟨_⟩⟩ := hm x.1
    obtain ⟨d', ⟨_⟩⟩ := hm x.2
    let _ := Functor.Monoidal.mapExactPairing q (m x.1) d
    let _ := Functor.Monoidal.mapExactPairing p (m x.2) d'
    have hd : ∃ y, Nonempty (ExactPairing (L.obj (hoObj (v x))) y) :=
      ⟨p.obj d' ⊗ q.obj d, ⟨exactPairingCongrLeft i⟩⟩
    rw [hL] at hd
    exact hcpt (v x) (isDualisable_iff_exactPairing.2 hd)
  have hfin : ∀ x (n : ℤ), factorsFiniteSums.{w} (hoFunctor.obj (underlyingSSet D)) ((B x)⟦n⟧) := by
    let _ : Preadditive ((truncation 2).obj (underlyingSSet D)).HomotopyCategory :=
      inferInstanceAs (Preadditive (hoFunctor.obj (underlyingSSet D)))
    have : HasZeroObject ((truncation 2).obj (underlyingSSet D)).HomotopyCategory :=
      inferInstanceAs (HasZeroObject (hoFunctor.obj (underlyingSSet D)))
    exact fun x n => (factorsFiniteSums.{w} _).le_shift n _
      (StableGeneration.factorsFiniteSums_of_isCardinalCompact hcoD (hB x))
  refine ProperPushforward.bijective_trace_of_equivalence L LC κ
    (fun x : (ι × ι) × ℤ => (B x.1)⟦x.2⟧)
    (fun Y J t ht => ProperPushforward.bijective_trace_of_generators t B hfin (fun Z hZ => ?_)
      fun x n => ht (x, n)) tr (fun ⟨x, n⟩ => ?_) N
  · -- detection
    let u := (shiftFunctorZero (hoFunctor.obj (underlyingSSet D)) ℤ)
    refine IsZero.of_full_of_faithful_of_isZero L Z (hdet _ fun i j => ⟨fun f g => ?_⟩)
    let e : p.obj (m i) ⊗ q.obj (m j) ≅ L.obj (B (j, i)) :=
      β_ _ _ ≪≫ (hBi (j, i)).some.symm
    refine (cancel_epi e.inv).1 ?_
    obtain ⟨f', hf'⟩ := L.map_surjective (e.inv ≫ f)
    obtain ⟨g', hg'⟩ := L.map_surjective (e.inv ≫ g)
    have h0 : ∀ f : B (j, i) ⟶ Z, f = 0 := fun f =>
      (cancel_epi (u.app (B (j, i))).hom).1 ((hZ (j, i) 0 _).trans comp_zero.symm)
    rw [← hf', ← hg', h0 f', h0 g']
  · -- the shifts of the products are products
    let a : Colours (isOperatorCategory_homotopyIndex C) := LC.obj ((LC.objPreimage (m x.1))⟦n⟧)
    let i₂ : (q.obj (m x.1))⟦n⟧ ≅ q.obj a :=
      (shiftFunctor _ n).mapIso (q.mapIso (LC.objObjPreimageIso _).symm ≪≫ e₂.app _) ≪≫
        (L.commShiftIso n).symm.app _ ≪≫ L.mapIso ((Q₀.commShiftIso n).symm.app _) ≪≫
          e₂.symm.app _
    let e : q.obj a ⊗ p.obj (m x.2) ≅ L.obj ((B x)⟦n⟧) :=
      whiskerRightIso i₂.symm _ ≪≫ ((MonoidalCategory.tensorRight _).commShiftIso n).app _ ≪≫
        (shiftFunctor _ n).mapIso (hBi x).some.symm ≪≫
          (L.commShiftIso n).symm.app _
    have key := ((p'.mapIso e).homFromEquiv (Z := I)).bijective.comp
      ((hbox a (m x.2) (hm x.2)).comp (e.homFromEquiv (Z := N₀)).symm.bijective)
    convert key using 1
    funext f
    simp

end InfinityCat.Operators

namespace DerivedGeometry.Prestack

open InfinityCat InfinityCat.Operators

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hsm : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    IsSymmetricMonoidal (modProj (algebraVertex R)))
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)
  (hst : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R}, IsStableCategory (moduleCategory R))
  (hmod : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1}),
    (∀ m, Small.{u} (K.obj m)) →
      IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)))
  (hadj : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
    ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)))
  {X Y : Prestack k} (f : X ⟶ Y)

omit [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)] in
include hsm hpres hst hmod hadj in
/-- **Exterior products test a trace on the self-intersection.**  For `X` and `X ×_Y X` perfect,
exterior products of dualisable sheaves detecting zero objects, and `Γ` carrying dualisable
objects to objects with a dual, a trace bijective at every `q a ⊗ p b` with `b` and `Γ b'`
dualisable is bijective at every sheaf on `X ×_Y X`. -/
theorem bijective_trace_of_boxes (hX : IsPerfectArtinStack X)
    (hT : IsPerfectArtinStack (fibreProduct f f))
    (hdet : ∀ {ι κ : Type u}
      (m : ι → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)))
      (n : κ → Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X))),
      (∀ i, ∃ d, Nonempty (ExactPairing (m i) d)) → (∀ j, ∃ d, Nonempty (ExactPairing (n j) d)) →
      (∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → Limits.IsZero Z) →
      (∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → Limits.IsZero Z) →
      ∀ Z, (∀ i j, Subsingleton
        ((colourPullback hq (fibreProduct.fst f f)).obj (m i) ⊗
          (colourPullback hq (fibreProduct.snd f f)).obj (n j) ⟶ Z)) → Limits.IsZero Z)
    {K : Type*} [Category* K] [MonoidalCategory K]
    {Γ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)) ⥤ K}
    (hΓ : ∀ b b', Nonempty (ExactPairing b b') → ∃ V, Nonempty (ExactPairing V (Γ.obj b')))
    {p'} (adjp : colourPullback hq (fibreProduct.fst f f) ⊣ p') {I}
    (N₀ : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq (fibreProduct f f))))
    (tr : p'.obj N₀ ⟶ I)
    (hbox : ∀ a b b' V, Nonempty (ExactPairing b b') → Nonempty (ExactPairing V (Γ.obj b')) →
      Function.Bijective fun g : (colourPullback hq (fibreProduct.snd f f)).obj a ⊗
        (colourPullback hq (fibreProduct.fst f f)).obj b ⟶ N₀ => p'.map g ≫ tr) (N) :
    Function.Bijective fun g : N ⟶ N₀ => p'.map g ≫ tr := by
  obtain ⟨hsX, hcX, -⟩ := qcoh_stable_cocomplete hq.1 hpres hst hadj X
  obtain ⟨hsT, hcT, -⟩ := qcoh_stable_cocomplete hq.1 hpres hst hadj (fibreProduct f f)
  obtain ⟨ι, m, hm, hmdet⟩ := hX.exists_dualisable_detecting hq hsm hpres hst hmod hadj
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_underlyingPullback hq hpres hst hadj
    (fibreProduct.fst f f) hT.2.1.1 hX.2.1.1 hT hX
  have := hT.2.1.1
  refine bijective_trace_of_tensorProducts (C := qcohMonoidal hq X)
    (D := qcohMonoidal hq (fibreProduct f f))
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst f f))
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd f f)) hsX hcX hsT hcT
    (locallySmall_hoFunctor hT.2.1.2.2.1)
    (fun _ hT' => preservesColimitsInEachVariable_qcoh hq hsm hpres hst hmod hadj _ hT')
    (fun x hx => (hT.2.2 x).2 hx)
    (preservesSmallColimits_underlyingPullback hq (fibreProduct.snd f f)
      fun Z => (qcoh_stable_cocomplete hq.1 hpres hst hadj Z).2.2)
    adj (preservesSmallColimits_of_adjunction hq hpres hst hadj _ hT.2.1.1 hX.2.1.1 adj hT hX)
    m hm (hdet m m hm hm hmdet hmdet) adjp tr (fun a b ⟨b', hb⟩ => ?_) N
  obtain ⟨V, hV⟩ := hΓ b b' hb
  exact hbox a b b' V hb hV

end DerivedGeometry.Prestack

end
