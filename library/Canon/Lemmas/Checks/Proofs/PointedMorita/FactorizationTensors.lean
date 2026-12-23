import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.Families
import Canon.Lemmas.Checks.PointedMorita.Proofs.Pushforward
import Canon.Lemmas.Checks.Proofs.PointedMorita.FactorizationCells
import Canon.Lemmas.Checks.Proofs.PointedMorita.PowerCells
import Canon.Lemmas.Checks.Proofs.PointedMorita.OneSheet
import Canon.Lemmas.Checks.Proofs.PointedMorita.SheetFamilies
import Canon.Lemmas.Checks.Proofs.PointedMorita.SheetManifold

/-!
# Tensor products of factorization algebras

The objects of the pointed Morita category `B` are locally constant factorization algebras on `ℝⁿ`.
A locally constant factorization algebra on `r` copies of `ℝⁿ` gives an object of `B⟨r⟩`, an
`r`-tuple of objects, and the maps of `Γ` take this object to the push-forwards of the algebra to
`ℝⁿ`, that is to the tensor products of the members of the tuple.

## Main results

* `HigherCat.PointedPresentation.exists_tensor`
* `HigherCat.IsPointedMoritaGamma.exists_tensor`
-/

universe u

open CategoryTheory SSet Simplicial TopologicalSpace InfinityCat MonoidalCategory Opposite HigherCat
open CartesianMonoidalCategory Limits Checks.PointedMorita ComparisonTheorems.TCPresentation

namespace FactorizationHomology

variable {n : ℕ} {r : SegalGamma} {V C : SSet.{u}} {q : V ⟶ NFin.{u}} {p : C ⟶ NDelta.{u} n}
  {t : C ⟶ V}
  {T : gammaUnder.{u}.obj (op (r : SegalGamma)) ⊗ nerve (Globular.{u} (flagIndex n 0)) ⟶ V}
  {H : nerve (OpenFam (Fin r × ULift.{u} (Fin n → ℝ))) ⟶ V}

/-- The restriction of a map of two variables to a vertex of the first one. -/
theorem lift_const_whiskerLeft_comp {A B D E : SSet.{u}} (v : A _⦋0⦌) (f : B ⟶ D) (G : A ⊗ D ⟶ E) :
    lift (SSet.const v) (𝟙 B) ≫ A ◁ f ≫ G = f ≫ lift (SSet.const v) (𝟙 D) ≫ G := by
  rw [lift_whiskerLeft_assoc, Category.id_comp, comp_lift_assoc, SSet.comp_const, Category.comp_id]

/-- The base of a map of two variables, restricted in the second one. -/
theorem whiskerLeft_comp_eq {A B D E V W : SSet.{u}} (f : B ⟶ D) {g : D ⟶ E} {G : A ⊗ E ⟶ W}
    {T : A ⊗ D ⟶ V} {q : V ⟶ W} (h : T ≫ q = A ◁ g ≫ G) :
    (A ◁ f ≫ T) ≫ q = A ◁ (f ≫ g) ≫ G := by
  rw [Category.assoc, h, MonoidalCategory.whiskerLeft_comp_assoc]

/-- Algebras with the same values on the copies of all flag grids have the same values on the copies
that a map keeps. -/
theorem areNaturallyEquivalentOver_sheet
    (hE : AreNaturallyEquivalentOver q
      (_ ◁ nerveMap (FlagGrid.toBase : CubeFlagGrid.{u} n 0 ⥤ _) ≫ T)
      (nerveProd (Under (FinPtd.of.{u} r)) (CubeFlagGrid.{u} n 0) ≫
        nerveMap ((𝟭 _).prod FlagGrid.toFam ⋙ sheets _ r) ≫ H))
    (ψ : FinPtd.ofGamma.{u}.obj r ⟶ FinPtd.ofGamma.{u}.obj (1 : ℕ)) : AreNaturallyEquivalentOver q
      (nerveMap (FlagGrid.toBase : CubeFlagGrid.{u} n 0 ⥤ _) ≫
        lift (SSet.const (gammaVertex ψ)) (𝟙 _) ≫ T)
      (nerveMap FlagGrid.toFam ≫ nerveMap (sheet _ ψ) ≫ H) := by
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left
    (lift (SSet.const (gammaVertex ψ)) (𝟙 (nerve (CubeFlagGrid.{u} n 0)))) hE
  have e : lift (SSet.const (gammaVertex ψ)) (𝟙 (nerve (CubeFlagGrid.{u} n 0))) ≫
      nerveProd (Under (FinPtd.ofGamma.{u}.obj r)) (CubeFlagGrid.{u} n 0) ≫
        nerveMap ((𝟭 _).prod FlagGrid.toFam ⋙ sheets _ r) =
      nerveMap FlagGrid.toFam ≫ nerveMap (sheet _ ψ) :=
    (congrArg (· ≫ nerveMap ((𝟭 _).prod FlagGrid.toFam ⋙ sheets _ r))
      (lift_const_comp_nerveProd (B := CubeFlagGrid.{u} n 0) (Under.mk ψ))).trans
        (congrArg (fun F => nerveMap (FlagGrid.toFam : CubeFlagGrid.{u} n 0 ⥤ _) ≫ nerveMap F)
          (sectR_comp_sheets _ ψ))
  exact (congrArg₂ (AreNaturallyEquivalentOver q) (lift_const_whiskerLeft_comp _ _ T)
    (congrArg (· ≫ H) e)).mp h

/-- The restriction of an algebra on `r` copies of a space to the copies that a map keeps. -/
theorem isOperadMap_sheet {Y : Type u} [TopologicalSpace Y] {A : nerve (OpenFam (Fin r × Y)) ⟶ V}
    (hA : IsOperadMap (OpenFam.proj _) q A)
    (ψ : FinPtd.ofGamma.{u}.obj r ⟶ FinPtd.ofGamma.{u}.obj (1 : ℕ)) :
    IsOperadMap (OpenFam.proj _) q (nerveMap (sheet Y ψ) ≫ A) :=
  OpenFam.isOperadMap_mapOpens _ _ hA

/-- The values of a family of algebras on the copies that a map keeps are composite algebras. -/
theorem isComposite_sheet (hq : InfinityCat.IsSymmetricMonoidal q)
    (hg : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric q r → HasGoodRelativeTensorProducts r)
    (ht : IsCutPullback q p t) (hH : IsOperadMap (OpenFam.proj _) q H)
    (hT : T ≫ q = _ ◁ nerveMap (CategoryOfElements.π (globularMaps.{u} _)) ≫ gammaBase.{u} n r)
    (ψ : FinPtd.ofGamma.{u}.obj r ⟶ FinPtd.ofGamma.{u}.obj (1 : ℕ))
    (hE : AreNaturallyEquivalentOver q
      (nerveMap (FlagGrid.toBase : CubeFlagGrid.{u} n 0 ⥤ _) ≫
        lift (SSet.const (gammaVertex ψ)) (𝟙 _) ≫ T)
      (nerveMap FlagGrid.toFam ≫ nerveMap (sheet _ ψ) ≫ H))
    {M : NDelta.over.{u} (flagIndex n 0) ⟶ C} (hM : M ≫ p = NDelta.overProj.{u} _)
    (hM' : M ≫ t = lift (SSet.const (gammaVertex ψ)) (𝟙 _) ≫
      _ ◁ nerveMap (toGlobular (flagIndex n 0)) ≫ T) : DeltaAlg.IsComposite p _ M := by
  have hN : (lift (SSet.const (gammaVertex ψ)) (𝟙 _) ≫ T) ≫ q =
      nerveMap (CategoryOfElements.π (globularMaps.{u} (flagIndex n 0))) ≫ NDelta.cut.{u} n :=
    (congrArg (lift _ _ ≫ ·) hT).trans ((lift_const_whiskerLeft_comp _ _ _).trans
      (congrArg (nerveMap _ ≫ ·) (lift_const_gammaVertex_comp ψ)))
  obtain ⟨A, hA, hA'⟩ : ∃ A, A ≫ t = lift (SSet.const (gammaVertex ψ)) (𝟙 _) ≫ T ∧
      A ≫ p = nerveMap (CategoryOfElements.π (globularMaps.{u} (flagIndex n 0))) :=
    ⟨ht.lift _ _ hN, ht.lift_fst _ _ _, ht.lift_snd _ _ _⟩
  obtain rfl : M = nerveMap (toGlobular (flagIndex n 0)) ≫ A := by
    refine ht.hom_ext ?_ ?_
    · exact hM'.trans ((lift_const_whiskerLeft_comp _ _ T).trans
        (congrArg (nerveMap (toGlobular _) ≫ ·) hA.symm))
    · exact hM.trans (congrArg (nerveMap (toGlobular _) ≫ ·) hA'.symm)
  refine isComposite_of_le_one (isDeltaMonoidal_of_isPullback_cut ht hq)
    (fun _ D r h => hg D r (IsDeltaOfSymmetric.of_isUnderlyingMonoidal ⟨t, ht⟩ h))
    (length_flagIndex_le n 0) (isDeltaAlg_toGlobular ⟨hA', fun e _ hi => ?_⟩)
  refine IsCoCartesianEdge.of_isPullback ht ?_
  obtain ⟨d, rfl, hd⟩ := FlagGrid.exists_isCoCartesianEdge_toFam
    (FlagGrid.exists_base_eq (lt_flagUpper n 0)
      (fun _ _ _ h => sub_le_sub_right (Nat.cast_le.2 h) 1) (monotone_flagUpper n 0))
    (isOperadMap_sheet hH ψ) hi
  rw [← hA] at hE
  exact (hE.isCoCartesianEdge_app_iff hq.isCoCartesianFibration d).2 hd

end FactorizationHomology

namespace HigherCat

open FactorizationHomology

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}

/-- A locally constant factorization algebra `H` on `r` copies of `ℝⁿ` gives an object of `B⟨r⟩`, an
`r`-tuple of objects, whose image under a map `ψ` to `⟨1⟩` is the push-forward to `ℝⁿ` of the
restriction of `H` to the copies that `ψ` keeps. -/
theorem PointedPresentation.exists_tensor (P : PointedPresentation S n B) (hn : 0 < n)
    {r : SegalGamma} {H : nerve (OpenFam (Fin r × ULift.{u} (Fin n → ℝ))) ⟶ P.values.total}
    (hH : IsLocallyConstantFactorizationAlgebra n P.values H) :
    ∃ x : (B.obj r).Obj, ∀ ψ : r ⟶ (1 : ℕ),
      P.IsCell 0 (nerveMap (sheet _ (FinPtd.ofGamma.{u}.map ψ)) ≫ H)
        (((B.map ψ).app _).app _ x) := by
  have h := P.isPointedMoritaRows
  obtain ⟨T, H', hH', e, hT, hΓ, hE⟩ := (h.1 _).exists_family_of_sheets
    P.values.isSymmetricMonoidal hH.1 hH.2
  have ht : IsCutPullback (P.pointedProj.app (op (zeroIndex m))) _ _ :=
    IsPullback.of_hasPullback _ (NDelta.cut n)
  have e₀ : nerveMap (toGlobular.{u} (flagIndex n 0)) ≫ nerveMap (CategoryOfElements.π _) =
    NDelta.overProj (zeroIndex n) := rfl
  obtain ⟨c, hc, hcw⟩ := exists_isComposite_of_family (I := zeroIndex n) (h.1 _).1 h.2.1 hn ht
    (m := r) (w := _ ◁ nerveMap (toGlobular (flagIndex n 0)) ≫ T)
    ((whiskerLeft_comp_eq _ hT).trans
      (congrArg (fun f => _ ◁ f ≫ InfinityCat.gammaBase.{u} n r) e₀))
    (fun x e => hΓ ((nerveMap (toGlobular (flagIndex n 0))).app _ x) e)
    fun β M hM hM' => isComposite_sheet (h.1 _).1 h.2.1 ht hH' hT _
      (areNaturallyEquivalentOver_sheet hE _) hM hM'
  obtain ⟨x, hx⟩ := exists_obj_isCellOf P.isAlgRowsEmbedding P.completion hc
  refine ⟨x, fun ψ => ⟨_, _, ?_, isOperadMap_sheet hH' _, ?_,
    areNaturallyEquivalentOver_sheet hE (FinPtd.ofGamma.{u}.map ψ)⟩⟩
  · exact (congrArg (fun M => IsCellOf (K := zeroIndex (n + 1 + m)) P.embedding P.completion M _)
      ((lift_const_whiskerLeft_comp _ _ T).symm.trans
        (congrArg (lift _ _ ≫ ·) hcw.symm))).mpr (hx ψ)
  · rw [Category.assoc, e]

/-- **The tensor product of objects is the push-forward of factorization algebras**: a locally
constant factorization algebra `H` on `r` copies of `ℝⁿ` is an object of `B⟨r⟩`, an `r`-tuple of
objects, and a map `ψ` to `⟨1⟩` takes it to the factorization algebra whose value at `U ⊆ ℝⁿ` is the
value of `H` at the copies of `U` that `ψ` keeps. -/
theorem IsPointedMoritaGamma.exists_tensor (h : IsPointedMoritaGamma S n B) (hn : 0 < n)
    {r : SegalGamma}
    {H : nerve (OpenFam (Fin r × ULift.{u} (Fin n → ℝ))) ⟶ h.presentation.values.total}
    (hH : IsLocallyConstantFactorizationAlgebra n h.presentation.values H) :
    ∃ x : (B.obj r).Obj, ∀ ψ : r ⟶ (1 : ℕ), h.presentation.IsCell 0
      (nerveMap (sheet _ (FinPtd.ofGamma.{u}.map ψ)) ≫ H) (((B.map ψ).app _).app _ x) :=
  h.presentation.exists_tensor hn hH

end HigherCat
