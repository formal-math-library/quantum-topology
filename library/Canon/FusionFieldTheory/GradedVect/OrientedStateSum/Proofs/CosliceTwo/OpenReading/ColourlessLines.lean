/-
Lines of a theory which forgets below.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalSurfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.MarkLoops
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.ColouredCells

/-!
# Lines of a theory which forgets below

Homotopy coherent maps in one component act homotopically on the lines with ends at units.  So
when a theory in a target lies, below, over one which factors through a map forgetting a
structure, lines above a family of lines whose image without the structure is constant have null
homotopic images below.

## Main results

* `FusionFieldTheory.CosliceTwo.mk_gammaLinesMap_strictify_eq`: **lines of coherent maps in one
  component.**
* `FusionFieldTheory.CosliceTwo.exists_mk_lines_eq_const`: **lines of a theory which forgets
  below.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace FusionFieldTheory.Stabilise

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {P A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}

/-- The map of lines with ends at units of a map of functors out of `Γ`. -/
abbrev gammaLinesMap (φ : P ⟶ A) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    (relHom (gammaUnit P)).obj K ⟶ (relHom (gammaUnit A)).obj K :=
  (relHomMap (u := gammaUnit P) (u' := gammaUnit A) (φ.app ((0 : ℕ) : SegalGamma))
    (φ.app ((1 : ℕ) : SegalGamma)) (φ.naturality _)).app K

/-- Maps of lines compose. -/
theorem gammaLinesMap_comp (φ : P ⟶ A) (θ : A ⟶ A') (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    gammaLinesMap (φ ≫ θ) K = gammaLinesMap φ K ≫ gammaLinesMap θ K :=
  NatTrans.congr_app (relHomMap_comp (u := gammaUnit P) (u' := gammaUnit A)
    (u'' := gammaUnit A') _ _ (φ.naturality _) _ _ (θ.naturality _)) K

/-- The map of lines of an identity is the identity. -/
theorem gammaLinesMap_id (K : (Fin 1 → SimplexCategory)ᵒᵖ) : gammaLinesMap (𝟙 A) K = 𝟙 _ :=
  NatTrans.congr_app (relHomMap_id (gammaUnit A)) K

/-- Lines of functors with Kan levels are Kan complexes. -/
theorem kanComplex_gammaLines (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : SSet.KanComplex ((relHom (gammaUnit A)).obj K) :=
  kanComplex_relHom_obj _ (kA _) (kA _) K

/-- Maps of lines of equivalences are equivalences. -/
theorem isWeakEquivalence_gammaLinesMap (φ : P ⟶ A)
    (kP : ∀ (m : SegalGamma) M, SSet.KanComplex ((P.obj m).obj M))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (hφ : ∀ m M, HigherCat.IsWeakEquivalence ((φ.app m).app M))
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : HigherCat.IsWeakEquivalence (gammaLinesMap φ K) :=
  isWeakEquivalence_relHomMap_app _ _ _ (kP _) (kP _) (kA _) (kA _) (hφ _) (hφ _) K

/-- The two ends of the paths of a functor act homotopically on lines. -/
theorem mk_gammaLinesMap_ev_eq (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HomotopyClass.mk (gammaLinesMap (pathGamma.ev A 0) K) =
      HomotopyClass.mk (gammaLinesMap (pathGamma.ev A 1) K) := by
  let c : A ⟶ pathGamma A :=
    { app := fun m =>
        { app := fun M => pathSpace.const ((A.obj m).obj M)
          naturality := fun _ _ φ => (pathSpace.const_map ((A.obj m).map φ)).symm }
      naturality := fun _ _ f => by
        ext M : 2
        exact (pathSpace.const_map ((A.map f).app M)).symm }
  have hc : ∀ i, gammaLinesMap c K ≫ gammaLinesMap (pathGamma.ev A i) K = 𝟙 _ := fun i => by
    have : c ≫ pathGamma.ev A i = 𝟙 A := by
      ext m M : 4
      exact pathSpace.const_ev _ i
    rw [← gammaLinesMap_comp, this, gammaLinesMap_id]
  have kP : ∀ (m : SegalGamma) M, SSet.KanComplex (((pathGamma A).obj m).obj M) := fun m M => by
    have := kA m M
    exact kanComplex_pathSpace _
  have := kanComplex_gammaLines kA K
  refine (isWeakEquivalence_gammaLinesMap c kA kP (fun m M => isWeakEquivalence_pathSpace_const _) K
    ((relHom (gammaUnit A)).obj K)).1 ?_
  simp only [HomotopyClass.precomp_mk, hc]

/-- **Homotopy coherent maps in one component give homotopic maps of lines.** -/
theorem mk_gammaLinesMap_strictify_eq {Z Z' : (symmMonoidalFun P A).Obj}
    (h : SSet.π₀.mk Z = SSet.π₀.mk Z') (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HomotopyClass.mk (gammaLinesMap (symmMonoidalFun.strictify Z) K) =
      HomotopyClass.mk (gammaLinesMap (symmMonoidalFun.strictify Z') K) := by
  refine congrArg (SSet.π₀.lift (fun X : (symmMonoidalFun P A).Obj =>
    HomotopyClass.mk (gammaLinesMap (symmMonoidalFun.strictify X) K)) ?_) h
  intro X Y γ
  obtain ⟨β, hβ⟩ := exists_strictify_homotopy γ.edge
  have e₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by decide
  have e₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by decide
  have h₀ := hβ 0
  have h₁ := hβ 1
  rw [e₀] at h₀
  rw [e₁] at h₁
  have hX : ((symmMonoidalFun P A).obj (op (zeroIndex (0 + 2)))).map (SimplexCategory.δ 1).op
      γ.edge = X := γ.src_eq
  have hY : ((symmMonoidalFun P A).obj (op (zeroIndex (0 + 2)))).map (SimplexCategory.δ 0).op
      γ.edge = Y := γ.tgt_eq
  rw [hX] at h₀
  rw [hY] at h₁
  rw [← h₀, ← h₁, gammaLinesMap_comp, gammaLinesMap_comp]
  exact HomotopyClass.mk_comp_congr_right _ (mk_gammaLinesMap_ev_eq
    (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M) K)

section Forget

variable {L Bse M Q : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  {P₃ A₃ : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}
  {p : L ⟶ Bse} {r : Bse ⟶ M} {μ : A₃ ⋙ truncation 2 1 ⟶ M} {q : P ⟶ Q}
  {s : Q ⟶ P₃ ⋙ truncation 2 1} {T₃ : P ⟶ P₃ ⋙ truncation 2 1}
  (hq : q ≫ s = T₃) (T : (symmMonoidalFun P L).Obj) (Z : (symmMonoidalFun P₃ A₃).Obj)
  (hT : SSet.π₀.mk (X := (symmMonoidalFun P M).core) (symmMonoidalFun.postcompObj (p ≫ r) T) =
    SSet.π₀.mk (symmMonoidalFun.postcompObj μ ((truncationPrecomp T₃ A₃).app (op ⦋0⦌) Z)))
  (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((Bse.obj m).obj K))
  (hr : ∀ m K, HigherCat.IsWeakEquivalence ((r.app m).app K))

include hq hT kB hr in
/-- **Lines of a theory which forgets below**: lines above the values of the theory on lines whose
image without the structure is constant have null homotopic images below. -/
theorem exists_mk_lines_eq_const {W : SSet.{0}} {K : (Fin 1 → SimplexCategory)ᵒᵖ}
    (y : W ⟶ (relHom (gammaUnit L)).obj K) (x : W ⟶ (relHom (gammaUnit P)).obj K)
    (hy : HomotopyClass.mk (y ≫ gammaLinesMap (symmMonoidalFun.resolutionUnit L) K) =
      HomotopyClass.mk (x ≫ gammaLinesMap (symmMonoidalFun.strictify T) K))
    {v : ((relHom (gammaUnit Q)).obj K) _⦋0⦌} (hx : x ≫ gammaLinesMap q K = SSet.const v) :
    ∃ u, HomotopyClass.mk (y ≫ gammaLinesMap p K) = HomotopyClass.mk (SSet.const u) := by
  let R := symmMonoidalFun.resolution (n := 0 + 2) M
  let f : Bse ⟶ R := r ≫ symmMonoidalFun.resolutionUnit M
  have kR : ∀ (m : SegalGamma) K, SSet.KanComplex ((R.obj m).obj K) :=
    fun m K => symmMonoidalFun.kanComplex_resolution_obj_obj M m K
  have := kanComplex_gammaLines kB K
  have := kanComplex_gammaLines kR K
  have hf : HigherCat.IsWeakEquivalence (gammaLinesMap f K) :=
    isWeakEquivalence_gammaLinesMap f kB kR (fun m K => (hr m K).comp
      (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app M m K)) K
  let X : Q ⟶ R := (s ≫ Functor.whiskerRight (symmMonoidalFun.strictify Z) (truncation 2 1) ≫
    resolutionTruncation (n := 2) A₃) ≫ resolutionMap μ
  refine exists_mk_eq_const_of_comp hf (v := (gammaLinesMap X K).app (op ⦋0⦌) v) ?_
  have e₁ : p ≫ f = symmMonoidalFun.resolutionUnit L ≫ resolutionMap (p ≫ r) := by
    rw [resolutionUnit_comp_resolutionMap, Category.assoc]
  have e₂ : symmMonoidalFun.strictify (symmMonoidalFun.postcompObj μ
      ((truncationPrecomp T₃ A₃).app (op ⦋0⦌) Z)) = q ≫ X := by
    refine (strictify_postcompObj μ _).trans ((congrArg (· ≫ resolutionMap μ)
      (strictify_truncationPrecomp (n := 2) T₃ Z)).trans ?_)
    simp only [X, ← hq, Category.assoc]
  refine (congrArg HomotopyClass.mk ((Category.assoc _ _ _).trans (congrArg (y ≫ ·)
    (((gammaLinesMap_comp p f K).symm.trans (congrArg (gammaLinesMap · K) e₁)).trans
      (gammaLinesMap_comp _ _ K))))).trans ?_
  refine (congrArg HomotopyClass.mk (Category.assoc _ _ _).symm).trans
    ((HomotopyClass.mk_comp_congr_left hy (gammaLinesMap (resolutionMap (p ≫ r)) K)).trans ?_)
  refine (congrArg HomotopyClass.mk ((Category.assoc _ _ _).trans (congrArg (x ≫ ·)
    ((gammaLinesMap_comp _ _ K).symm.trans
      (congrArg (gammaLinesMap · K) (strictify_postcompObj (p ≫ r) T).symm))))).trans ?_
  refine (HomotopyClass.mk_comp_congr_right x (mk_gammaLinesMap_strictify_eq hT K)).trans
    (congrArg HomotopyClass.mk ?_)
  rw [e₂, gammaLinesMap_comp, ← Category.assoc, hx, SSet.const_comp]

end Forget

end FusionFieldTheory.CosliceTwo
