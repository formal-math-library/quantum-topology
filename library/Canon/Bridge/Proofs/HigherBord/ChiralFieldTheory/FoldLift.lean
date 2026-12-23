import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.PathLift
import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.HigherCat.Truncation
import Canon.Lemmas.HigherCat.ExtensionFoldSegal
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# Maps from fold Segal spaces to truncations lift to the underlying fold Segal spaces

A map from a functor on Segal's category with values in n-fold Segal spaces to the truncation of one
with values in (n+1)-uple Segal spaces lifts to the truncation of the underlying fold Segal spaces,
up to paths and after replacing the source by a functor with a trivial fibration onto it.

## Main results

* `HigherCat.Bridge.exists_foldLift`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {n : ℕ}

/-- Appending a last entry to a multi-index and forgetting it again. -/
def initAppendIso (n : ℕ) :
    𝟭 (Fin n → SimplexCategory) ≅ appendZeroFunctor n 1 ⋙ initFunctor n :=
  eqToIso (appendZeroFunctor_comp_initFunctor n).symm

/-- Forgetting the last entry after collapsing it. -/
theorem initFunctor_map_collapseLast (K : Fin (n + 1) → SimplexCategory) :
    (initFunctor n).map ((collapseLast n).app K) =
      (initAppendIso n).hom.app ((initFunctor n).obj K) := by
  have proj : ∀ {f g : Fin n → SimplexCategory} (h : f = g) (j : Fin n),
      (eqToHom h : f ⟶ g) j = eqToHom (congrFun h j) := by
    rintro f g rfl j
    rfl
  funext j
  refine Eq.trans ?_ ((congrFun (eqToHom_app (appendZeroFunctor_comp_initFunctor n).symm
    ((initFunctor n).obj K)) j).trans (proj _ j)).symm
  show Fin.lastCases
    (motive := fun j => K j ⟶ (appendZeroFunctor n 1).obj ((initFunctor n).obj K) j) _ _
      j.castSucc = _
  rw [Fin.lastCases_castSucc]
  rfl

/-- The truncation of an extension, as a natural map. -/
def truncateExtension (R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (R ⋙ extensionFunctor n) ⋙ truncation n 1 ⟶ R where
  app m := Functor.whiskerRight (NatTrans.op (initAppendIso n).hom) (R.obj m)
  naturality _ _ f := NatTrans.ext (funext fun _ => ((R.map f).naturality _).symm)

/-- **Lifts to the underlying fold Segal spaces.** -/
theorem exists_foldLift {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hR : ∀ m, IsNFoldSegal (R.obj m))
    (kR : ∀ m K, SSet.KanComplex ((R.obj m).obj K)) (h : R ⟶ Y ⋙ truncation n 1) :
    ∃ (R' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (ρ : R' ⟶ R)
      (ψ : R' ⟶ (Y ⋙ underlyingSegal (n + 1)) ⋙ truncation n 1),
      (∀ m K, (MorphismProperty.monomorphisms SSet.{u}).rlp ((ρ.app m).app K)) ∧
      ∀ (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory)
        (r : ((R'.obj m).obj (op ((initFunctor n).obj K))) _⦋0⦌),
        SSet.π₀.mk ((((underlyingSegalCounit (n + 1)).app (Y.obj m)).app (op K)).app _
          ((((truncation.ι n).app ((Y ⋙ underlyingSegal (n + 1)).obj m)).app (op K)).app _
            (((ψ.app m).app (op ((initFunctor n).obj K))).app _ r))) =
          SSet.π₀.mk ((((truncation.ι n).app (Y.obj m)).app (op K)).app _
            (((h.app m).app (op ((initFunctor n).obj K))).app _
              (((ρ.app m).app (op ((initFunctor n).obj K))).app _ r))) := by
  let E : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1) := R ⋙ extensionFunctor n
  let H : E ⟶ Y :=
    Functor.whiskerRight h (extensionFunctor n) ≫ Functor.whiskerLeft Y (truncation.ι n)
  let U := underlyingSegal.{u} (n + 1)
  let w : (E ⋙ U) ⋙ truncation n 1 ⟶ R :=
    Functor.whiskerRight (Functor.whiskerLeft E (underlyingSegalCounit (n + 1))) (truncation n 1) ≫
      truncateExtension R
  have kE : ∀ m K, SSet.KanComplex ((E.obj m).obj K) := fun m K => kR m _
  have sE : ∀ m, IsNFoldSegal (E.obj m) := fun m => isNFoldSegal_extension (fun K => kR m _) (hR m)
  have hU : ∀ m K, IsWeakEquivalence (((underlyingSegalCounit (n + 1)).app (E.obj m)).app K) :=
    fun m => isWeakEquivalence_underlyingSegalCounit_app_app (n + 1) _ (kE m) (sE m).2
  have hw : ∀ m K, IsWeakEquivalence ((w.app m).app K) := fun m K =>
    (hU m _).comp (isWeakEquivalence_of_isIso ((R.obj m).map ((initAppendIso n).hom.app K.unop).op))
  obtain ⟨R', ρ, g, -, hρ, hg⟩ := exists_pathLift_gamma (𝟙 R) w kR
    (fun m K => (isNUpleSegal_underlyingSegal (n + 1) _ (kE m) (sE m).1).kanComplex_obj 0 _) kR hw
  refine ⟨R', ρ, g ≫ Functor.whiskerRight (Functor.whiskerRight H U) (truncation n 1), hρ,
    fun m K r => ?_⟩
  let K' := (initFunctor n).obj K
  let u := ((g.app m).app (op K')).app (op ⦋0⦌) r
  have e₁ : (((underlyingSegalCounit (n + 1)).app (Y.obj m)).app (op K)).app (op ⦋0⦌)
      ((((truncation.ι n).app ((Y ⋙ U).obj m)).app (op K)).app _
        (((((truncation n 1).map (U.map (H.app m))).app (op K')).app _ u))) =
      ((H.app m).app (op K)).app _ (((w.app m).app (op K')).app _ u) := by
    have h₁ : (U.map (H.app m)).app (op ((appendZeroFunctor n 1).obj K')) ≫
        (U.obj (Y.obj m)).map ((collapseLast n).app K).op ≫
          ((underlyingSegalCounit (n + 1)).app (Y.obj m)).app (op K) =
        ((underlyingSegalCounit (n + 1)).app (E.obj m)).app (op ((appendZeroFunctor n 1).obj K')) ≫
          (E.obj m).map ((collapseLast n).app K).op ≫ (H.app m).app (op K) := by
      rw [← (U.map (H.app m)).naturality_assoc]
      refine (congrArg ((U.obj (E.obj m)).map ((collapseLast n).app K).op ≫ ·) (congrArg
        (fun f => f.app (op K)) ((underlyingSegalCounit (n + 1)).naturality (H.app m)))).trans ?_
      exact ((underlyingSegalCounit (n + 1)).app (E.obj m)).naturality_assoc
        ((collapseLast n).app K).op ((H.app m).app (op K))
    have h₂ : (E.obj m).map ((collapseLast n).app K).op =
        (R.obj m).map ((initAppendIso n).hom.app K').op :=
      congrArg (fun t => (R.obj m).map (Quiver.Hom.op t)) (initFunctor_map_collapseLast K)
    rw [h₂] at h₁
    exact congrArg (fun t => t.app (op ⦋0⦌) u) h₁
  refine (congrArg SSet.π₀.mk e₁).trans ?_
  exact π₀_mk_app_eq ((H.app m).app (op K)) (hg m (op K') r)

end HigherCat.Bridge
