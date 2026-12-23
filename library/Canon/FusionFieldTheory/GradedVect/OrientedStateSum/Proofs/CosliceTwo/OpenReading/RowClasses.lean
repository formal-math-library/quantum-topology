/-
Lines below which are in the class of the stabilised lines in the model.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowsHomotopy

/-!
# Classes of rows of planar lines

Let a theory with colours lie, below, over a stabilised theory and let lines lie over its lines up
to homotopy.  Read in the base and restricted along a section of the colours, they lift to lines
of the first directions of the target, and in a fibrant model under the target those lines are in
the class of the stabilised lines.  Unlike `exists_rowsHomotopy` this asks nothing of units: only
the class of the lines is used where the loops at the units are connected.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_sameClass_rowLines`: **the lines and their classes.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace FusionFieldTheory.Stabilise

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {P P' L Bse M : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  {P₃ A₃ D F F' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}
  {Φ : D ⟶ F} {ι : D ⟶ A₃} {d : F ⋙ truncation 2 1 ⟶ Bse} {p : L ⟶ Bse} {r : Bse ⟶ M}
  {μ : A₃ ⋙ truncation 2 1 ⟶ M} {α : symmMonoidalFun.resolution A₃ ⟶ F'} {ω : F ⟶ F'}
  (kD : ∀ (m : SegalGamma) K, SSet.KanComplex ((D.obj m).obj K))
  (kF : ∀ (m : SegalGamma) K, SSet.KanComplex ((F.obj m).obj K))
  (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((Bse.obj m).obj K))
  (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
  (hd₁ : ∀ m K, HigherCat.IsWeakEquivalence ((d.app m).app K))
  (hμ : ∀ m K, HigherCat.IsWeakEquivalence ((μ.app m).app K))
  (hd : Functor.whiskerRight Φ (truncation 2 1) ≫ d ≫ r =
    Functor.whiskerRight ι (truncation 2 1) ≫ μ)
  (hω : Φ ≫ ω = ι ≫ symmMonoidalFun.resolutionUnit A₃ ≫ α)
  (hFR : Canon.IsInjectivelyFibrant (lineDiagram (gammaUnit (F ⋙ truncation 2 1))))
  (hB : Canon.IsInjectivelyFibrant (lineDiagram (gammaUnit Bse)))
  (hR : Canon.IsInjectivelyFibrant (lineDiagram (gammaUnit (F' ⋙ truncation 2 1))))
  (T₃ : P ⟶ P₃ ⋙ truncation 2 1) (T : (symmMonoidalFun P L).Obj)
  (Z : (symmMonoidalFun P₃ A₃).Obj)
  (hT : SSet.π₀.mk (X := (symmMonoidalFun P M).core) (symmMonoidalFun.postcompObj (p ≫ r) T) =
    SSet.π₀.mk (symmMonoidalFun.postcompObj μ ((truncationPrecomp T₃ A₃).app (op ⦋0⦌) Z)))

include kD kF kB hΦ hd₁ hμ hd hω hFR hB hR hT in
/-- **The lines below and their classes.** See the module's doc. -/
theorem exists_sameClass_rowLines {x : lineDiagram (gammaUnit P) ⟶ lineDiagram (gammaUnit L)}
    (hx : SameClass (x ≫ gammaLines (symmMonoidalFun.resolutionUnit L) ≫
        Canon.InjectiveReplacement.unit _)
      (gammaLines (symmMonoidalFun.strictify T) ≫ Canon.InjectiveReplacement.unit _))
    (c : P' ⟶ P) :
    ∃ s : lineDiagram (gammaUnit P') ⟶ lineDiagram (gammaUnit (F ⋙ truncation 2 1)),
      SameClass (s ≫ gammaLines d) (gammaLines c ≫ x ≫ gammaLines p) ∧
      SameClass (s ≫ gammaLines (Functor.whiskerRight ω (truncation 2 1)))
        (gammaLines (c ≫ T₃ ≫ Functor.whiskerRight (symmMonoidalFun.strictify Z ≫ α)
          (truncation 2 1))) := by
  let M' := symmMonoidalFun.resolution (n := 0 + 2) M
  let wt : symmMonoidalFun.resolution A₃ ⋙ truncation 2 1 ⟶ M' :=
    resolutionTruncation (n := 2) A₃ ≫ resolutionMap μ
  let r' : Bse ⟶ M' := r ≫ symmMonoidalFun.resolutionUnit M
  have kM : ∀ (m : SegalGamma) K, SSet.KanComplex ((M'.obj m).obj K) :=
    fun m K ↦ symmMonoidalFun.kanComplex_resolution_obj_obj M m K
  have kA : ∀ (m : SegalGamma) K,
      SSet.KanComplex (((symmMonoidalFun.resolution A₃ ⋙ truncation 2 1).obj m).obj K) :=
    fun m _ ↦ symmMonoidalFun.kanComplex_resolution_obj_obj A₃ m _
  have kFt : ∀ (m : SegalGamma) K, SSet.KanComplex (((F ⋙ truncation 2 1).obj m).obj K) :=
    fun m _ ↦ kF m _
  have kDt : ∀ (m : SegalGamma) K, SSet.KanComplex (((D ⋙ truncation 2 1).obj m).obj K) :=
    fun m _ ↦ kD m _
  have hwt : ∀ m K, HigherCat.IsWeakEquivalence ((wt.app m).app K) := fun m K ↦
    (isWeakEquivalence_resolutionTruncation m K).comp (isWeakEquivalence_resolutionMap hμ m K)
  let uY := Canon.InjectiveReplacement.unit (lineDiagram (gammaUnit M'))
  have hY : Canon.IsInjectivelyFibrant
      (Canon.InjectiveReplacement.obj (lineDiagram (gammaUnit M'))) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun _ ↦
      kanComplex_relHom_obj _ (kM _) (kM _) _
  let st : P' ⟶ symmMonoidalFun.resolution A₃ ⋙ truncation 2 1 :=
    c ≫ T₃ ≫ Functor.whiskerRight (symmMonoidalFun.strictify Z) (truncation 2 1)
  obtain ⟨s, hs⟩ := exists_sameClass_lift hFR hB
    (isLevelwiseWeakEquivalence_gammaLines d kFt kB hd₁) (gammaLines c ≫ x ≫ gammaLines p)
  refine ⟨s, hs, ?_⟩
  -- the lines, read in the base, are those of the stabilised theory
  have hc : SameClass ((gammaLines c ≫ x ≫ gammaLines p) ≫ gammaLines r' ≫ uY)
      (gammaLines st ≫ gammaLines wt ≫ uY) := by
    obtain ⟨e, he⟩ := hY (Canon.InjectiveReplacement.unit
        (lineDiagram (gammaUnit (symmMonoidalFun.resolution (n := 0 + 2) L)))) inferInstance
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _)
      (gammaLines (resolutionMap (p ≫ r)) ≫ uY)
    have h₁ := Canon.mapSpace.π₀_mk_ofHom_comp_right hx e
    simp only [Category.assoc, he] at h₁
    rw [← Category.assoc (gammaLines (symmMonoidalFun.resolutionUnit L)), ← gammaLines_comp,
      resolutionUnit_comp_resolutionMap, ← Category.assoc (gammaLines _) (gammaLines _),
      ← gammaLines_comp, ← strictify_postcompObj, Category.assoc p r] at h₁
    have h₂ := sameClass_gammaLines_strictify hY uY hT
    rw [strictify_postcompObj μ ((truncationPrecomp T₃ A₃).app (op ⦋0⦌) Z),
      strictify_truncationPrecomp] at h₂
    have h₃ := Canon.mapSpace.π₀_mk_ofHom_comp_left (gammaLines c) (h₁.trans h₂)
    simp only [st, wt, r', gammaLines_comp, Category.assoc] at h₃ ⊢
    exact h₃
  obtain ⟨σ, hσ⟩ := exists_sameClass_comp_eq hR
    (i := gammaLines wt ≫ uY) (fun n ↦ (isLevelwiseWeakEquivalence_gammaLines wt kA kM hwt n).comp
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ n))
    (gammaLines (Functor.whiskerRight α (truncation 2 1)))
  have hωσ : SameClass (gammaLines (Functor.whiskerRight ω (truncation 2 1)))
      ((gammaLines d ≫ gammaLines r' ≫ uY) ≫ σ) := by
    refine sameClass_of_precomp hR (isLevelwiseWeakEquivalence_gammaLines
      (Functor.whiskerRight Φ (truncation 2 1)) kDt kFt fun m _ ↦ hΦ m _) ?_
    have e₁ : Functor.whiskerRight Φ (truncation 2 1) ≫ d ≫ r' = Functor.whiskerRight
        (ι ≫ symmMonoidalFun.resolutionUnit A₃) (truncation 2 1) ≫ wt := by
      simp only [r', wt, Functor.whiskerRight_comp, Category.assoc]
      rw [reassoc_of% hd, reassoc_of% (resolutionUnit_comp_resolutionTruncation (n := 2) A₃),
        resolutionUnit_comp_resolutionMap]
    have e₂ : Functor.whiskerRight Φ (truncation 2 1) ≫ Functor.whiskerRight ω (truncation 2 1) =
        Functor.whiskerRight (ι ≫ symmMonoidalFun.resolutionUnit A₃) (truncation 2 1) ≫
          Functor.whiskerRight α (truncation 2 1) := by
      simp only [← Functor.whiskerRight_comp, hω, Category.assoc]
    have h := Canon.mapSpace.π₀_mk_ofHom_comp_left (gammaLines (Functor.whiskerRight
      (ι ≫ symmMonoidalFun.resolutionUnit A₃) (truncation 2 1))) hσ.symm
    simp only [← Category.assoc, ← gammaLines_comp] at h ⊢
    simp only [Category.assoc] at e₁ e₂ ⊢
    rw [e₁, e₂]
    simpa only [Category.assoc] using h
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_left s hωσ).trans ?_
  have h₁ := Canon.mapSpace.π₀_mk_ofHom_comp_right
    ((Canon.mapSpace.π₀_mk_ofHom_comp_right hs (gammaLines r' ≫ uY)).trans hc) σ
  have h₂ := Canon.mapSpace.π₀_mk_ofHom_comp_left (gammaLines st) hσ
  simp only [st, gammaLines_comp, Functor.whiskerRight_comp, Category.assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

end FusionFieldTheory.CosliceTwo
