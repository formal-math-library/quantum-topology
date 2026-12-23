/-
Tests of the comparisons of inverse images and external products.
-/
import Canon.LanglandsSatake.PullbackComparison
import Canon.LanglandsSatake.ExternalProduct
import Canon.Lemmas.LanglandsSatake.ExternalProduct.AssociativityComparisons
import Canon.Lemmas.LanglandsSatake.Fibre.ComparisonUnique
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferCompose
import Canon.Lemmas.LanglandsSatake.InverseImage.PullbackComposition
import Canon.Lemmas.LanglandsSatake.InverseImage.PullbackHomExt

/-!
# Tests of the comparisons of inverse images and external products

The comparison of inverse images along a composite is one map, the inverse of the composition
isomorphism.  The comparisons of pairings are closed under following by a map and are not zero as
soon as one of the prescribed values is not.  The external products of three modules have exactly
one associator, it is invertible, and for the functions on a non-empty product neither zero nor its
double is one.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Opposite

namespace LanglandsSatake.PullbackComparisonTests

variable {k : Type u} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}

section Composition

variable [CharZero k] [Smooth Z.hom]

/-- There is at most one comparison of inverse images. -/
theorem isPullbackComposition_unique {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {γ γ' : transferPullback h M ⟶ transferPullback f (transferPullback g M)}
    (hγ : IsPullbackComposition hfg M γ) (hγ' : IsPullbackComposition hfg M γ') : γ = γ' := by
  subst hfg
  exact transferPullback_hom_ext _ fun V m =>
    (hγ _ V m le_rfl le_rfl).trans (hγ' _ V m le_rfl le_rfl).symm

/-- The composition isomorphism of inverse images gives the comparison. -/
theorem isPullbackComposition_compIso [Smooth Y.hom] (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    IsPullbackComposition (rfl : f ≫ g = _) M ((transferPullbackCompIso f g).inv.app M) := by
  intro W V m hW hW'
  have key : ((transferPullbackCompIso f g).hom.app M).val.app (op W)
      (transferUnitOn f (transferPullback g M) hW' (transferUnitOn g M le_rfl m)) =
        transferUnitOn (f ≫ g) M hW m := by
    refine (transferPullbackCompIso_hom_sheafTmul f g ⟨_, hW'⟩ ⟨V, le_rfl⟩
      (pullbackOperator f W) (pullbackOperator g (g.left ⁻¹ᵁ V)) m).trans ?_
    exact congrArg (fun z => sheafTmul (transferBimodule (f ≫ g)) (M := M.val) ⟨V, hW⟩ z m)
      (composeOperators_pullbackOperator hW')
  rw [← key]
  exact congrArg (fun e => e.val.app (op W)
    (transferUnitOn f (transferPullback g M) hW' (transferUnitOn g M le_rfl m)))
      ((transferPullbackCompIso f g).hom_inv_id_app M)

end Composition

section Pairing

variable {X' Y' Z' : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X} {q : Z ⟶ Y} {p' : Z' ⟶ X'}
  {q' : Z' ⟶ Y'} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {M' : SheafOfModules.{u} (differentialOperatorSheaf X')}
  {N' : SheafOfModules.{u} (differentialOperatorSheaf Y')}
  {E' : SheafOfModules.{u} (differentialOperatorSheaf Z')}

/-- A comparison of pairings is not zero where a prescribed value is not. -/
theorem isPairingPullback_ne_zero {F : Z' ⟶ Z} {a : X' ⟶ X} {b : Y' ⟶ Y}
    {φ : DModulePairing p q M N E} {φ' : DModulePairing p' q' M' N' E'}
    {u : ∀ U : X.left.Opens, DSections M U →+ DSections M' (a.left ⁻¹ᵁ U)}
    {v : ∀ V : Y.left.Opens, DSections N V →+ DSections N' (b.left ⁻¹ᵁ V)}
    {θ : transferPullback F E ⟶ E'} (h : IsPairingPullback F φ φ' u v θ)
    {W : Z'.left.Opens} {U : X.left.Opens} {V : Y.left.Opens} (m : DSections M U)
    (n : DSections N V) (hW : W ≤ F.left ⁻¹ᵁ (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V))
    (hW' : W ≤ p'.left ⁻¹ᵁ (a.left ⁻¹ᵁ U) ⊓ q'.left ⁻¹ᵁ (b.left ⁻¹ᵁ V))
    (hne : restrictDSection E' hW' (φ'.app (a.left ⁻¹ᵁ U) (b.left ⁻¹ᵁ V) (u U m) (v V n)) ≠ 0) :
    θ ≠ 0 := by
  rintro rfl
  exact hne (h W U V m n hW hW').symm

end Pairing

section Associator

variable {A B C P Q R L : Over (Spec (CommRingCat.of k))}
  {pA : P ⟶ A} {pB : P ⟶ B} {qP : R ⟶ P} {qC : R ⟶ C} {rB : Q ⟶ B} {rC : Q ⟶ C}
  {sA : L ⟶ A} {sQ : L ⟶ Q}
  {MA : SheafOfModules.{u} (differentialOperatorSheaf A)}
  {MB : SheafOfModules.{u} (differentialOperatorSheaf B)}
  {MC : SheafOfModules.{u} (differentialOperatorSheaf C)}
  {EP : SheafOfModules.{u} (differentialOperatorSheaf P)}
  {ER : SheafOfModules.{u} (differentialOperatorSheaf R)}
  {EQ : SheafOfModules.{u} (differentialOperatorSheaf Q)}
  {EL : SheafOfModules.{u} (differentialOperatorSheaf L)}

/-- The associator is not zero where a triple product is not. -/
theorem isPairingAssociator_ne_zero {F : R ⟶ L} {φ : DModulePairing pA pB MA MB EP}
    {ψ : DModulePairing qP qC EP MC ER} {φ' : DModulePairing rB rC MB MC EQ}
    {ψ' : DModulePairing sA sQ MA EQ EL} {θ : transferPullback F EL ⟶ ER}
    (h : IsPairingAssociator F φ ψ φ' ψ' θ) {W : R.left.Opens} {U : A.left.Opens}
    {V : B.left.Opens} {V' : C.left.Opens} (m : DSections MA U) (n : DSections MB V)
    (l : DSections MC V')
    (hW : W ≤ F.left ⁻¹ᵁ (sA.left ⁻¹ᵁ U ⊓ sQ.left ⁻¹ᵁ (rB.left ⁻¹ᵁ V ⊓ rC.left ⁻¹ᵁ V')))
    (hW' : W ≤ qP.left ⁻¹ᵁ (pA.left ⁻¹ᵁ U ⊓ pB.left ⁻¹ᵁ V) ⊓ qC.left ⁻¹ᵁ V')
    (hne : restrictDSection ER hW' (ψ.app _ V' (φ.app U V m n) l) ≠ 0) : θ ≠ 0 := by
  rintro rfl
  exact hne (h W U V V' m n l hW hW').symm

end Associator

section ExternalProduct

attribute [local instance] smooth_prod

variable [CharZero k] (P Q R : Over (Spec (CommRingCat.of k))) [Smooth P.hom] [Smooth Q.hom]
  [Smooth R.hom]

/-- The external products of three modules have exactly one associator. -/
theorem existsUnique_externalAssociator (M : SheafOfModules.{u} (differentialOperatorSheaf P))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Q))
    (L : SheafOfModules.{u} (differentialOperatorSheaf R)) :
    ∃! θ, IsPairingAssociator (Limits.prod.associator P Q R).hom (externalPairing P Q M N)
      (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj M).obj N) L) (externalPairing Q R N L)
      (externalPairing P (Q ⨯ R) M (((externalProduct Q R).obj N).obj L)) θ :=
  ⟨_, isPairingAssociator_externalProductAssociator P Q R M N L, fun _ h =>
    IsPairingAssociator.eq (by simp [Limits.prod.lift_fst])
      (by simp [Limits.prod.lift_fst, Limits.prod.lift_snd_assoc])
      (by simp [Limits.prod.lift_snd, Limits.prod.lift_snd_assoc])
      (isGeneratedBy_externalPairing P (Q ⨯ R) M _) (isGeneratedBy_externalPairing Q R N L) h
      (isPairingAssociator_externalProductAssociator P Q R M N L)⟩

/-- The associator of external products is invertible. -/
theorem isIso_externalAssociator {M : SheafOfModules.{u} (differentialOperatorSheaf P)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Q)}
    {L : SheafOfModules.{u} (differentialOperatorSheaf R)} {θ}
    (h : IsPairingAssociator (Limits.prod.associator P Q R).hom (externalPairing P Q M N)
      (externalPairing (P ⨯ Q) R (((externalProduct P Q).obj M).obj N) L) (externalPairing Q R N L)
      (externalPairing P (Q ⨯ R) M (((externalProduct Q R).obj N).obj L)) θ) : IsIso θ := by
  rw [(existsUnique_externalAssociator P Q R M N L).unique h
    (isPairingAssociator_externalProductAssociator P Q R M N L)]
  infer_instance

/-- For the functions on a non-empty product zero is no associator. -/
theorem not_isPairingAssociator_zero [Nonempty ((P ⨯ Q) ⨯ R).left] :
    ¬ IsPairingAssociator (Limits.prod.associator P Q R).hom
      (externalPairing P Q (structureModule P) (structureModule Q))
      (externalPairing (P ⨯ Q) R
        (((externalProduct P Q).obj (structureModule P)).obj (structureModule Q)) (structureModule R))
      (externalPairing Q R (structureModule Q) (structureModule R))
      (externalPairing P (Q ⨯ R) (structureModule P)
        (((externalProduct Q R).obj (structureModule Q)).obj (structureModule R))) 0 := fun h => by
  have := isIso_externalAssociator P Q R h
  exact add_self_ne_zero_of_structureModule P Q R
    (0 : (modulePullback (Limits.prod.associator P Q R).hom).obj
        (((externalProduct P (Q ⨯ R)).obj (structureModule P)).obj
          (((externalProduct Q R).obj (structureModule Q)).obj (structureModule R))) ⟶
      ((externalProduct (P ⨯ Q) R).obj
          (((externalProduct P Q).obj (structureModule P)).obj (structureModule Q))).obj
        (structureModule R)) (add_zero _)

/-- For those functions twice the associator is no associator. -/
theorem not_isPairingAssociator_add_self [Nonempty ((P ⨯ Q) ⨯ R).left] {θ}
    (h : IsPairingAssociator (Limits.prod.associator P Q R).hom
      (externalPairing P Q (structureModule P) (structureModule Q))
      (externalPairing (P ⨯ Q) R
        (((externalProduct P Q).obj (structureModule P)).obj (structureModule Q)) (structureModule R))
      (externalPairing Q R (structureModule Q) (structureModule R))
      (externalPairing P (Q ⨯ R) (structureModule P)
        (((externalProduct Q R).obj (structureModule Q)).obj (structureModule R))) θ) :
    ¬ IsPairingAssociator (Limits.prod.associator P Q R).hom
      (externalPairing P Q (structureModule P) (structureModule Q))
      (externalPairing (P ⨯ Q) R
        (((externalProduct P Q).obj (structureModule P)).obj (structureModule Q)) (structureModule R))
      (externalPairing Q R (structureModule Q) (structureModule R))
      (externalPairing P (Q ⨯ R) (structureModule P)
        (((externalProduct Q R).obj (structureModule Q)).obj (structureModule R))) (θ + θ) :=
  fun h₂ => not_isPairingAssociator_zero P Q R
    (add_eq_left.1 ((existsUnique_externalAssociator P Q R _ _ _).unique h₂ h) ▸ h)

end ExternalProduct

end LanglandsSatake.PullbackComparisonTests

end
