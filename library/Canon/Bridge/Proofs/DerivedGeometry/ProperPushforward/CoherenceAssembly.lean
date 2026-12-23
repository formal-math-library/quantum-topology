import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.Approximation
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.CoherentGeneration
import Canon.Lemmas.DerivedGeometry.ProperPushforward.HeartDevissage
import Canon.Lemmas.DerivedGeometry.QuasiCompactScheme.Proofs.SeparatedDiagonal
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.AffineOpens
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Pushforwards of coherent sheaves from those of sheaves in one degree

The coherent sheaves on a scheme almost of finite type form a triangulated subcategory of the
homotopy category of quasi-coherent sheaves, and those on the source of a proper map are built by
finitely many triangles from their truncations in one degree.  So pushforward carries coherent
sheaves to coherent sheaves as soon as it does so for those with homology in degree zero alone.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.1.

## Main results

* `DerivedGeometry.Prestack.isTriangulated_coherentObjects`: the triangulated subcategory;
* `DerivedGeometry.Prestack.forall_mem_coherentObjects_pushforward_of_heart`: the reduction.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial Opposite InfinityFoundations InfinityCat
open scoped ZeroObject

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

section

variable {Z : Prestack k}

/-- The coherent sheaves, as a property of objects of the homotopy category, are closed under
isomorphisms. -/
theorem isClosedUnderIsomorphisms_coherentObjects :
    ObjectProperty.IsClosedUnderIsomorphisms
      (fun X : hoFunctor.obj (QCoh Z : SSet.{u + 1}) => X.as.as ∈ coherentObjects Z) :=
  ⟨fun e hX => mem_coherentObjects_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ hX⟩

variable
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ))}

/-- **The coherent sheaves form a triangulated subcategory.** -/
theorem isTriangulated_coherentObjects
    (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh Z : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    (hZ : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj) :
    ObjectProperty.IsTriangulated
      (fun X : hoFunctor.obj (QCoh Z : SSet.{u + 1}) => X.as.as ∈ coherentObjects Z) := by
  have hT := isEquivalence_toAnimated k
  have hD := isStableCategory_qcoh Z
  have := hD.quasicategory
  obtain ⟨m, y, hy, hy'⟩ := exists_dgPoints_cover hT hcov
  have hM := fun i => isStableCategory_underlying_modProj (v := (dgPoints.algebra Z).app _ (y i))
  have := fun i => (hM i).quasicategory
  choose _ _ _ _ _ φ _ hdist' using fun i => exists_isTriangulated_hoFunctor _ (hM i)
  choose _ hev using fun i => exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_underlyingEvaluation Z (y i)) (hM i).exists_zero ψ (φ i) hD.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Z) fun _ => inferInstance) hdist
    (hdist' i)
  have := fun i => isNoetherianRing_zeroHomology_of_isAffineOpenPoint hZ (y i) (hy i)
  have hval := fun i => isTriangulated_coherentValues (φ i) (hdist' i)
  let P : Fin m → ObjectProperty (hoFunctor.obj (QCoh Z : SSet.{u + 1})) := fun i =>
    (coherentValues _).inverseImage (hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor
  have hiso := fun i =>
    isClosedUnderIsomorphisms_coherentValues (v := (dgPoints.algebra Z).app _ (y i))
  have hPi : ∀ i, (P i).IsClosedUnderIsomorphisms := fun i =>
    have := hiso i
    inferInstanceAs ((coherentValues _).inverseImage _).IsClosedUnderIsomorphisms
  have hP : ∀ i, (P i).IsTriangulated := fun i => by
    have := hiso i
    have := hval i
    have := hev i
    exact inferInstanceAs ((coherentValues _).inverseImage _).IsTriangulated
  have key : ∀ X : hoFunctor.obj (QCoh Z : SSet.{u + 1}),
      X.as.as ∈ coherentObjects Z ↔ ∀ i, P i X := fun X =>
    ⟨fun hX i a => by
      obtain ⟨b, c, hb⟩ := hX.1
      exact ⟨⟨b, c, hb _ (hy i) a⟩, hX.2 _ (hy i) a⟩,
    fun hX => mem_coherentObjects_of_charts hT (c := fun i => ⟨y i, hy i⟩) hy'
      (exists_basicOpen (Y := Z) hT) fun i => hX i⟩
  have := isClosedUnderIsomorphisms_coherentObjects (Z := Z)
  exact
    { exists_zero := ⟨0, isZero_zero _, (key _).2 fun i => (P i).prop_zero⟩
      isStableUnderShiftBy := fun n => ⟨fun X hX => (key _).2 fun i =>
        (P i).le_shift n X ((key X).1 hX i)⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT' h₁ h₃ => (key _).2 fun i =>
        have := hP i
        have := hPi i
        (P i).ext_of_isTriangulatedClosed₂ T hT' ((key _).1 h₁ i) ((key _).1 h₃ i) }

end

/-- **Pushforward keeps coherence if it does so for coherent sheaves in degree zero.** -/
theorem forall_mem_coherentObjects_pushforward_of_heart {X Y : Prestack k} (f : X ⟶ Y)
    (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y)
    {hqX : SSet.Quasicategory (QCoh X : SSet.{u + 1})}
    {hqY : SSet.Quasicategory (QCoh Y : SSet.{u + 1})}
    (fqc : (⟨(QCoh X : SSet.{u + 1}), hqX⟩ : SSet.QCat.{u + 1}) ⟶
      ⟨(QCoh Y : SSet.{u + 1}), hqY⟩)
    (hadj : Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) fqc))
    (hheart : ∀ F ∈ coherentObjects X, (∀ (c : AffineChart X) (a) (n : ℤ), n ≠ 0 →
      ((valueTuple X F c.1).obj a).toDGModule.HomologyVanishes n) →
        fqc.hom.app _ F ∈ coherentObjects Y) :
    ∀ x ∈ coherentObjects X, fqc.hom.app _ x ∈ coherentObjects Y := by
  intro x hx
  obtain ⟨adjf⟩ := hadj
  have hT := isEquivalence_toAnimated k
  -- the triangulated homotopy categories and the exact pushforward
  have hSX := isStableCategory_qcoh X
  have hSY := isStableCategory_qcoh Y
  have := hSX.quasicategory
  have := hSY.quasicategory
  obtain ⟨_, _, _, _, _, φ, _, hdist⟩ := exists_isTriangulated_hoFunctor _ hSX
  obtain ⟨_, _, _, _, _, ψ, _, hdist'⟩ := exists_isTriangulated_hoFunctor _ hSY
  obtain ⟨_, hpt⟩ := exists_isTriangulated_of_preservesSmallColimits.{u, u + 1}
    (C := (QCoh Y : SSet.{u + 1})) (D := (QCoh X : SSet.{u + 1})) (F := underlyingPullback f)
    (preservesSmallColimits_underlyingPullback_field f) hSX.exists_zero ψ φ hSY.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh Y) fun _ => inferInstance) hdist' hdist
  let push : hoFunctor.obj (QCoh X : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh Y : SSet.{u + 1}) :=
    (hoFunctor.map fqc.hom).toFunctor
  let adj : (hoFunctor.map (underlyingPullback f)).toFunctor ⊣ push :=
    adjf.homotopyCategoryAdjunction
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have : push.IsTriangulated := adj.isTriangulated_rightAdjoint
  -- the t-structure read on charts, and the two triangulated properties
  obtain ⟨t, hle, hge⟩ := (isTStructure_connectiveSheaves_of_hasAffineDiagonal
    hX.hasAffineDiagonal hX.1.2).exists_homotopy_tStructure hdist
  let Q : ObjectProperty (hoFunctor.obj (QCoh X : SSet.{u + 1})) :=
    fun Z => Z.as.as ∈ coherentObjects X
  let PY : ObjectProperty (hoFunctor.obj (QCoh Y : SSet.{u + 1})) :=
    fun Z => Z.as.as ∈ coherentObjects Y
  have hQ : Q.IsTriangulated := isTriangulated_coherentObjects hdist hX.isAlmostFiniteType hX.1.2
  have : PY.IsTriangulated := isTriangulated_coherentObjects hdist' hY.isAlmostFiniteType hY.1.2
  have : PY.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_coherentObjects
  have htr : ∀ (n : ℤ) (Z : hoFunctor.obj (QCoh X : SSet.{u + 1})), Q Z →
      Q ((t.truncLE n).obj Z) ∧ Q ((t.truncGE (n + 1)).obj Z) := fun n Z hZ => by
    obtain ⟨s₁, h₁, s₂, h₂, a, b, c, hT', hs₁, hs₂⟩ := exists_coherent_truncation hdist hSX
      (fun y _ => preservesSmallColimits_underlyingEvaluation X y)
      (Set.ext fun F => (hle F).symm) hge (fun F hF y hy => hF ⟨y, hy⟩) hZ n
    obtain ⟨e, -⟩ := t.triangle_iso_exists hT'
      (t.triangleLEGE_distinguished n (n + 1) rfl (hoObj Z.as.as))
      (Iso.refl _) n (n + 1) (TStructure.IsLE.mk hs₁) (TStructure.IsGE.mk hs₂)
      (inferInstanceAs (t.IsLE ((t.truncLE n).obj (hoObj Z.as.as)) n))
      (inferInstanceAs (t.IsGE ((t.truncGE (n + 1)).obj (hoObj Z.as.as)) (n + 1)))
    have e₀ : (hoObj Z.as.as : hoFunctor.obj (QCoh X : SSet.{u + 1})) = Z := rfl
    have e₁ : (hoObj s₁ : hoFunctor.obj (QCoh X : SSet.{u + 1})) ≅
        (t.truncLE n).obj (hoObj Z.as.as) :=
      Triangle.π₁.mapIso e
    have e₃ : (hoObj s₂ : hoFunctor.obj (QCoh X : SSet.{u + 1})) ≅
        (t.truncGE (n + 1)).obj (hoObj Z.as.as) := Triangle.π₃.mapIso e
    rw [e₀] at e₁ e₃
    exact ⟨mem_coherentObjects_of_retract ⟨e₁.inv, e₁.hom, e₁.inv_hom_id⟩ h₁,
      mem_coherentObjects_of_retract ⟨e₃.inv, e₃.hom, e₃.inv_hom_id⟩ h₂⟩
  -- bounds, read on a finite cover by charts
  obtain ⟨b, c, hbc⟩ := hx.1
  obtain ⟨m, y, hy, hy'⟩ := exists_dgPoints_cover hT hX.1.2
  obtain ⟨a, ha⟩ := plus_of_mem_coherentObjects φ (t := t) (fun F => (hge F).2) hx
  have hb : t.IsLE (hoObj x : hoFunctor.obj (QCoh X : SSet.{u + 1})) (-b) :=
    isLE_of_homologyVanishes φ (fun F => (hle F).2) (c := fun i => ⟨y i, hy i⟩) hy' _ (-b)
      fun i a n hn => hbc _ (hy i) a n (Or.inl (by omega))
  -- dévissage
  refine ProperPushforward.prop_of_bounded (P := PY.inverseImage push) t Q
    (fun n Z hZ => (htr n Z hZ).1) (fun n Z hZ => ?_) ?_
    (X := hoObj x) hx hb ha
  · obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact (htr n Z hZ).2
  -- an object in one degree is a shift of one in degree zero
  intro n Z hZ hl hg
  have hS : Q (Z⟦n⟧) := Q.le_shift n Z hZ
  have hl₀ := (hle _).1 (t.le_shift n n 0 (add_zero n) Z hl.le)
  have hg₀ := (hge _).1 (t.ge_shift n n 0 (add_zero n) Z hg.ge)
  have h₀ : PY (push.obj (Z⟦n⟧)) := hheart _ hS fun c a l hl' => by
    rcases lt_or_gt_of_ne hl' with h | h
    · exact hl₀ c.1 a l h
    · exact hg₀ c a l h
  exact PY.prop_of_iso (((push.commShiftIso (-n)).app (Z⟦n⟧)).symm ≪≫
    push.mapIso ((shiftFunctorCompIsoId _ n (-n) (add_neg_cancel n)).app Z))
    (PY.le_shift (-n) _ h₀)

end DerivedGeometry.Prestack

end
