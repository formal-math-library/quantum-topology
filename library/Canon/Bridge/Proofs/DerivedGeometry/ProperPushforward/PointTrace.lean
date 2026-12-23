import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalColours
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.DiagonalKappa
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.InitialPointCounit
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.PointData
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.TraceAtPoint
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.UnitShifts
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalAffine

/-!
# The trace on the diagonal at an affine point

Let classes `u₀ : O ⟶ V` and `a : V ⟶ W` of sheaves on `X`, `O` a unit, correspond after every
monoidal functor, as the unit and the trace on the diagonal do.  At a dg point where the homology
of `V` is finite free in degrees `[0, d]`, in degree `0` on the image of a class of `O` and in
degree `d` of rank one, the homology of `W` is in degree `d` only and `a` identifies it there.
For the restriction to the diagonal at an affine open with coordinates these hypotheses hold
(Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 5.1).

## Main results

* `DerivedGeometry.Prestack.homology_of_trace_classes`: the statement at a point;
* `DerivedGeometry.Prestack.homology_of_trace_diagonal`: at an affine open with coordinates.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet InfinityCat CommDGAlgCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **Classes corresponding after every monoidal functor, at a point over a discrete algebra.** -/
theorem homology_of_trace_classes {X : Prestack k}
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {y : (dgPoints X : SSet.{u + 1}) _⦋0⦌}
    (hy : (dgPoints.algebra X).app _ y = algebraVertex R)
    (hR : ∀ q : ℤ, q ≠ 0 → homogeneousCycles R.1 q ≤ homogeneousBoundaries R.1 q)
    {O V W : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory}
    (u₀ : O ⟶ V) (a : V ⟶ W)
    (oX : (underlyingToColours (qcohMonoidal hq X)).obj O ≅ 𝟙_ _)
    (hΦ : ∀ {M : Type (u + 1)} [Category.{u + 1} M] [MonoidalCategory M]
      (F : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)) ⥤ M) [F.Monoidal],
      ∃ Φ : ∀ z : M, (z ⊗ F.obj ((underlyingToColours (qcohMonoidal hq X)).obj V) ⟶
          F.obj ((underlyingToColours (qcohMonoidal hq X)).obj W)) ≃
        (z ⟶ F.obj ((underlyingToColours (qcohMonoidal hq X)).obj V)),
      (∀ {z z' : M} (f : z' ⟶ z) (g : z ⊗ _ ⟶ _), Φ z' (f ▷ _ ≫ g) = f ≫ Φ z g) ∧
      Φ (𝟙_ M) ((λ_ _).hom ≫ F.map ((underlyingToColours (qcohMonoidal hq X)).map a)) =
        Functor.LaxMonoidal.ε F ≫
          F.map (oX.inv ≫ (underlyingToColours (qcohMonoidal hq X)).map u₀))
    {d : ℤ} (hd : 0 ≤ d)
    (hsub : ∀ n, n < 0 ∨ d < n →
      Subsingleton ((sheafHomologyIn n X).obj (HomotopyCategory.mk y, V)).module)
    (hfree : ∀ n, Module.Free ((sheafHomologyIn n X).obj (HomotopyCategory.mk y, V)).ring
        ((sheafHomologyIn n X).obj (HomotopyCategory.mk y, V)).module ∧
      Module.Finite ((sheafHomologyIn n X).obj (HomotopyCategory.mk y, V)).ring
        ((sheafHomologyIn n X).obj (HomotopyCategory.mk y, V)).module)
    (hu : ∃ ξ : ((sheafHomologyIn 0 X).obj (HomotopyCategory.mk y, O)).module,
      Function.Bijective fun r : ((sheafHomologyIn 0 X).obj (HomotopyCategory.mk y, V)).ring =>
        r • ((sheafHomologyIn 0 X).map (Prod.mkHom (𝟙 (HomotopyCategory.mk y)) u₀)).map ξ)
    (htop : ∃ t : ((sheafHomologyIn d X).obj (HomotopyCategory.mk y, V)).module,
      Function.Bijective fun r : ((sheafHomologyIn d X).obj
        (HomotopyCategory.mk y, V)).ring => r • t) :
    (∀ n, n ≠ d → Subsingleton
        ((sheafHomologyIn n X).obj (HomotopyCategory.mk y, W)).module) ∧
      Function.Bijective ((sheafHomologyIn d X).map
        (Prod.mkHom (𝟙 (HomotopyCategory.mk y)) a)).map := by
  obtain ⟨_, _⟩ := exists_monoidalPreadditive_homotopyMod R
  obtain ⟨_, _, e, e₀, h, he, hend, hzero, hnat, hdec⟩ := exists_unitShifts_of_discrete R hR
  obtain ⟨F, hF, -, hpt⟩ := exists_pointFunctor hq hy
  obtain ⟨Φ, hnatΦ, ht⟩ := hΦ (colourMap hF)
  exact homology_of_trace hF hpt hend hzero e₀ he h hnat hdec u₀ a oX.symm Φ hnatΦ ht hd hsub
    hfree hu htop

/-- **The trace on the diagonal at an affine open with coordinates**: the homology of the sheaf
receiving the trace is in degree `d` only, and the trace identifies it with that of the restricted
pushforward of the structure sheaf. -/
theorem homology_of_trace_diagonal {X Y : Prestack k} {f : X ⟶ Y}
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hY : InfinityCat.IsEquivalence Y.proj)
    (hdiag : HasAffineDiagonal X.proj)
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (hy : IsAffineOpenPoint X y.1.1)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (hR : (dgPoints.algebra X).app _ y = algebraVertex R)
    (hd : ∀ q : ℤ, q ≠ 0 → homogeneousCycles R.1 q ≤ homogeneousBoundaries R.1 q)
    [Algebra.FiniteType k R.1.zeroHomology] {d : ℕ} (r : Fin d → R.1.zeroHomology)
    (b : Module.Basis (Fin d) R.1.zeroHomology Ω[R.1.zeroHomology⁄k])
    (hb : ∀ j, b j = KaehlerDifferential.D k R.1.zeroHomology (r j))
    {GD : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1})).HomotopyCategory}
    (adjD : mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f))) ⊣
      GD)
    (v : HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1}))
        (structureSheaf (fibreProduct f f)) ⟶
      GD.obj (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
          (structureSheaf X)))
    (hv : (mapHomotopyCategory
        ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).map v ≫
        adjD.counit.app (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
          (structureSheaf X)) =
      eqToHom (mapHomotopyCategory_structureSheaf (selfDiagonal f)))
    {W : ((SSet.truncation 2).obj (QCoh X : SSet.{u + 1})).HomotopyCategory}
    (a : (mapHomotopyCategory
        ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).obj
          (GD.obj (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
          (structureSheaf X))) ⟶ W)
    (oX : (underlyingToColours (qcohMonoidal hq X)).obj
      ((mapHomotopyCategory ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).obj
        (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh (fibreProduct f f) : SSet.{u + 1}))
        (structureSheaf (fibreProduct f f)))) ≅ 𝟙_ _)
    (hΦ : ∀ {M : Type (u + 1)} [Category.{u + 1} M] [MonoidalCategory M]
      (F : Colours (isOperatorCategory_homotopyIndex (qcohMonoidal hq X)) ⥤ M) [F.Monoidal],
      ∃ Φ : ∀ z : M, (z ⊗ F.obj ((underlyingToColours (qcohMonoidal hq X)).obj
            ((mapHomotopyCategory
              ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).obj
                (GD.obj (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
          (structureSheaf X))))) ⟶
          F.obj ((underlyingToColours (qcohMonoidal hq X)).obj W)) ≃
        (z ⟶ F.obj ((underlyingToColours (qcohMonoidal hq X)).obj
            ((mapHomotopyCategory
              ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).obj
                (GD.obj (HomotopyCategory.mk (V := (SSet.truncation 2).obj (QCoh X : SSet.{u + 1}))
          (structureSheaf X)))))),
      (∀ {z z' : M} (f : z' ⟶ z) (g : z ⊗ _ ⟶ _), Φ z' (f ▷ _ ≫ g) = f ≫ Φ z g) ∧
      Φ (𝟙_ M) ((λ_ _).hom ≫ F.map ((underlyingToColours (qcohMonoidal hq X)).map a)) =
        Functor.LaxMonoidal.ε F ≫ F.map (oX.inv ≫
          (underlyingToColours (qcohMonoidal hq X)).map ((mapHomotopyCategory
            ((SSet.truncation 2).map (underlyingPullback (selfDiagonal f)))).map v))) :
    (∀ n, n ≠ (d : ℤ) → Subsingleton
        ((sheafHomologyIn n X).obj (HomotopyCategory.mk y, W)).module) ∧
      Function.Bijective ((sheafHomologyIn d X).map
        (Prod.mkHom (𝟙 (HomotopyCategory.mk y)) a)).map := by
  let D := selfDiagonal f
  have hD₁ : D ≫ fibreProduct.fst f f = 𝟙 X := fibreProduct.lift_fst _ _ rfl
  have hD₂ : D ≫ fibreProduct.snd f f = 𝟙 X := fibreProduct.lift_snd _ _ rfl
  have haff := isAffineMorphism_dgPointsMap_diagonalReplacement hY hdiag hD₁ hD₂ hT
  obtain ⟨w, hw⟩ := (exists_isStronglyInitial_pointFibreProduct_iff
    (dgPointsMap (pathReplacement.proj D)) ((dgPointsMap D).app _ y)).1 (haff _)
  have hv' : v = adjD.homEquiv _ _ (eqToHom (mapHomotopyCategory_structureSheaf D)) :=
    (Equiv.symm_apply_eq _).1 ((adjD.homEquiv_counit _ _ _).trans hv)
  have hz := algebra_app_dgPointsMap D hR
  obtain ⟨h₁, h₂, h₃, h₄⟩ := pointData_diagonal hT hY D hD₁ hD₂ y hy R hR hd r b hb w hw v
    (structureOne (fibreProduct f f) ((dgPointsMap D).app _ y)) fun P g hg hg₀ => by
      have hg' : (dgPoints.algebra (fibreProduct f f)).app _
          (sliceArrow (pathReplacement.proj D) w).edge = (algebraEdge g).edge := hg
      have hP : (dgPoints.algebra (pathReplacement D)).app _
          ((Limits.pullback.fst (dgPointsMap (pathReplacement.proj D))
            (altSlice.forget _)).app _ w) = algebraVertex P := by
        refine (congrArg (fun φ : (dgPoints (pathReplacement D) : SSet.{u + 1}) ⟶ DGAlgebra k =>
          φ.app (op ⦋0⦌) ((Limits.pullback.fst (dgPointsMap (pathReplacement.proj D))
            (altSlice.forget _)).app _ w))
          (dgPointsMap_algebra (pathReplacement.proj D))).symm.trans ?_
        refine ((sliceArrow (pathReplacement.proj D) w).map
          (dgPoints.algebra (fibreProduct f f))).tgt_eq.symm.trans ?_
        exact (congrArg ((DGAlgebra k).δ 0) hg').trans (algebraEdge g).tgt_eq
      refine ⟨fun n => (RingHom.comp (homologyZeroMap g) (sheafRingEquiv n hz _).toRingHom),
        fun n => replacementKappa D adjD haff hw n hP,
        fun n => hg₀.comp (sheafRingEquiv n hz _).bijective,
        fun n r m => replacementKappa_smul D adjD haff hw n hP hz g hg' r m, ?_⟩
      rw [hv']
      exact congrArg Subtype.val (replacementKappa_one D adjD haff hw hP)
  exact homology_of_trace_classes hR hd ((mapHomotopyCategory
    ((SSet.truncation 2).map (underlyingPullback D))).map v) a oX hΦ (Int.natCast_nonneg d)
    h₁ h₂ ⟨_, h₃⟩ h₄

end DerivedGeometry.Prestack

end
