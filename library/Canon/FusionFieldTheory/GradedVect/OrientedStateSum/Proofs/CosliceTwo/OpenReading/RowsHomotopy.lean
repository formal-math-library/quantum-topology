/-
Lines of rows of planar surfaces and one homotopy from them to the stabilised lines.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ColourlessLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalJoins
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PairDiagrams
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.ColouredCells

/-!
# Rows of planar surfaces and the stabilised lines

Let a theory with colours lie, below, over a stabilised theory, and let a map of the lines with
their units lie over its lines.  Read in the base and restricted along a section of the colours,
that map is, up to a homotopy relative to the units, that of one map of lines to a part of the
target.  In a fibrant model under the part, this map is joined to the lines of the stabilised
theory by one homotopy natural in the length, which carries units into units.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.linePair`: the lines with their units.
* `FusionFieldTheory.CosliceTwo.exists_rowsHomotopy`: **the rows and the homotopy.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace FusionFieldTheory.Stabilise

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {A B C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}

/-- **The lines with their units**, in all lengths. -/
abbrev linePair (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)) :
    PairIndexing SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  pairDiagram (unitLines (gammaUnit A))

/-- The map of lines and units of a map of functors out of `Γ`. -/
def linePairMap (φ : A ⟶ B) : linePair A ⟶ linePair B :=
  pairMap (unitLineMap (φ.app ((0 : ℕ) : SegalGamma))) (gammaLines φ) (unitLines_map _ _ _)

/-- Maps of lines with units compose. -/
theorem linePairMap_comp (φ : A ⟶ B) (ψ : B ⟶ C) :
    linePairMap (φ ≫ ψ) = linePairMap φ ≫ linePairMap ψ := by
  rw [linePairMap, linePairMap, linePairMap, pairMap_comp]
  refine pairMap_congr ?_ (gammaLines_comp φ ψ) _ _
  refine NatTrans.ext (funext fun n ↦ ?_)
  change ((curryMap (φ.app _ ≫ ψ.app _)).app (op ⦋1⦌)).app _ = _
  rw [curryMap_comp]
  rfl

/-- The identity gives the identity. -/
theorem linePairMap_id : linePairMap (𝟙 A) = 𝟙 (linePair A) := by
  refine pair_ext (NatTrans.ext (funext fun n ↦ ?_)) (NatTrans.ext (funext fun n ↦ ?_))
  · change ((curryMap (𝟙 _)).app (op ⦋1⦌)).app _ = 𝟙 _
    rw [curryMap_id]
    rfl
  · exact NatTrans.congr_app gammaLines_id n

/-- Equivalences give equivalences of lines with units. -/
theorem isLevelwiseWeakEquivalence_linePairMap (φ : A ⟶ B)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K))
    (hφ : ∀ m K, HigherCat.IsWeakEquivalence ((φ.app m).app K)) :
    Canon.IsLevelwiseWeakEquivalence (linePairMap φ) :=
  isLevelwiseWeakEquivalence_pairMap _
    (fun n ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_unitLineMap_app _ (hφ _) n))
    (isLevelwiseWeakEquivalence_gammaLines φ kA kB hφ)

/-- Lines with units of functors with Kan levels are Kan complexes. -/
theorem kanComplex_linePair (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (x : PairIndexing SimplexCategoryᵒᵖ) : SSet.KanComplex ((linePair A).obj x) := by
  obtain ⟨n, v⟩ := x
  fin_cases v
  exacts [kA _ _, kanComplex_gammaLines kA _]

/-- A map into a replacement of lines with units is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_linePairMap_unit (φ : A ⟶ B)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K))
    (hφ : ∀ m K, HigherCat.IsWeakEquivalence ((φ.app m).app K)) :
    Canon.IsLevelwiseWeakEquivalence
      (linePairMap φ ≫ Canon.InjectiveReplacement.unit (linePair B)) := fun x ↦
  (isLevelwiseWeakEquivalence_linePairMap φ kA kB hφ x).comp
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ x)

section Rows

variable {P P' L Bse M : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  {P₃ A₃ D F F' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}
  {Φ : D ⟶ F} {ι : D ⟶ A₃} {d : F ⋙ truncation 2 1 ⟶ Bse} {p : L ⟶ Bse} {r : Bse ⟶ M}
  {μ : A₃ ⋙ truncation 2 1 ⟶ M} {α : symmMonoidalFun.resolution A₃ ⟶ F'} {ω : F ⟶ F'}
  (kD : ∀ (m : SegalGamma) K, SSet.KanComplex ((D.obj m).obj K))
  (kF : ∀ (m : SegalGamma) K, SSet.KanComplex ((F.obj m).obj K))
  (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((Bse.obj m).obj K))
  (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
  (hd₁ : ∀ m K, HigherCat.IsWeakEquivalence ((d.app m).app K))
  (hr : ∀ m K, HigherCat.IsWeakEquivalence ((r.app m).app K))
  (hμ : ∀ m K, HigherCat.IsWeakEquivalence ((μ.app m).app K))
  (hd : Functor.whiskerRight Φ (truncation 2 1) ≫ d ≫ r =
    Functor.whiskerRight ι (truncation 2 1) ≫ μ)
  (hω : Φ ≫ ω = ι ≫ symmMonoidalFun.resolutionUnit A₃ ≫ α)
  (hFV : Canon.IsInjectivelyFibrant
    (unitLineDiagram ((F ⋙ truncation 2 1).obj ((0 : ℕ) : SegalGamma))))
  (hFR : Canon.IsInjectivelyFibrant (lineDiagram (gammaUnit (F ⋙ truncation 2 1))))
  (hV : Canon.IsInjectivelyFibrant
    (unitLineDiagram ((F' ⋙ truncation 2 1).obj ((0 : ℕ) : SegalGamma))))
  (hR : Canon.IsInjectivelyFibrant (lineDiagram (gammaUnit (F' ⋙ truncation 2 1))))
  (T₃ : P ⟶ P₃ ⋙ truncation 2 1) (T : (symmMonoidalFun P L).Obj)
  (Z : (symmMonoidalFun P₃ A₃).Obj)
  (hT : SSet.π₀.mk (X := (symmMonoidalFun P M).core) (symmMonoidalFun.postcompObj (p ≫ r) T) =
    SSet.π₀.mk (symmMonoidalFun.postcompObj μ ((truncationPrecomp T₃ A₃).app (op ⦋0⦌) Z)))

include kD kF kB hΦ hd₁ hr hμ hd hω hFV hFR hV hR hT in
/-- **The rows of planar surfaces and their homotopy to the stabilised lines**, natural in the
length and relative to the units. -/
theorem exists_rowsHomotopy {x : linePair P ⟶ linePair L}
    (hx : SameClass (x ≫ linePairMap (symmMonoidalFun.resolutionUnit L) ≫
        Canon.InjectiveReplacement.unit _)
      (linePairMap (symmMonoidalFun.strictify T) ≫ Canon.InjectiveReplacement.unit _))
    (c : P' ⟶ P) :
    ∃ (a : unitLineDiagram (P'.obj ((0 : ℕ) : SegalGamma)) ⟶
        unitLineDiagram ((F ⋙ truncation 2 1).obj ((0 : ℕ) : SegalGamma)))
      (ψ : lineDiagram (gammaUnit P') ⟶ lineDiagram (gammaUnit (F ⋙ truncation 2 1)))
      (hψ : unitLines (gammaUnit P') ≫ ψ = a ≫ unitLines (gammaUnit (F ⋙ truncation 2 1))),
      SameClass (pairMap a ψ hψ ≫ linePairMap d ≫ Canon.InjectiveReplacement.unit _)
          (linePairMap c ≫ x ≫ linePairMap p ≫ Canon.InjectiveReplacement.unit _) ∧
        ∃ (H : lineDiagram (gammaUnit P') ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
            lineDiagram (gammaUnit (F' ⋙ truncation 2 1)))
          (K : unitLineDiagram (P'.obj ((0 : ℕ) : SegalGamma)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
            unitLineDiagram ((F' ⋙ truncation 2 1).obj ((0 : ℕ) : SegalGamma))),
          Functor.whiskerRight (unitLines (gammaUnit P')) (tensorRight (Δ[1] : SSet.{0})) ≫ H =
              K ≫ unitLines (gammaUnit (F' ⋙ truncation 2 1)) ∧
            (∀ n, SSet.ι₀ ≫ H.app n =
              (ψ ≫ gammaLines (Functor.whiskerRight ω (truncation 2 1))).app n) ∧
            (∀ n, SSet.ι₁ ≫ H.app n = (gammaLines (c ≫ T₃ ≫ Functor.whiskerRight
              (symmMonoidalFun.strictify Z ≫ α) (truncation 2 1))).app n) ∧
            (∀ n, SSet.ι₀ ≫ K.app n = (a ≫ unitLineMap
              ((Functor.whiskerRight ω (truncation 2 1)).app ((0 : ℕ) : SegalGamma))).app n) ∧
            ∀ n, SSet.ι₁ ≫ K.app n = (unitLineMap ((c ≫ T₃ ≫ Functor.whiskerRight
              (symmMonoidalFun.strictify Z ≫ α) (truncation 2 1)).app
                ((0 : ℕ) : SegalGamma))).app n := by
  let Ft := F ⋙ truncation 2 1
  let F't := F' ⋙ truncation 2 1
  let M' := symmMonoidalFun.resolution (n := 0 + 2) M
  let wt : symmMonoidalFun.resolution A₃ ⋙ truncation 2 1 ⟶ M' :=
    resolutionTruncation (n := 2) A₃ ≫ resolutionMap μ
  let r' : Bse ⟶ M' := r ≫ symmMonoidalFun.resolutionUnit M
  have kM : ∀ (m : SegalGamma) K, SSet.KanComplex ((M'.obj m).obj K) :=
    fun m K ↦ symmMonoidalFun.kanComplex_resolution_obj_obj M m K
  have kA : ∀ (m : SegalGamma) K,
      SSet.KanComplex (((symmMonoidalFun.resolution A₃ ⋙ truncation 2 1).obj m).obj K) :=
    fun m _ ↦ symmMonoidalFun.kanComplex_resolution_obj_obj A₃ m _
  have kL : ∀ (m : SegalGamma) K,
      SSet.KanComplex (((symmMonoidalFun.resolution (n := 0 + 2) L).obj m).obj K) :=
    fun m K ↦ symmMonoidalFun.kanComplex_resolution_obj_obj L m K
  have kFt : ∀ (m : SegalGamma) K, SSet.KanComplex ((Ft.obj m).obj K) := fun m _ ↦ kF m _
  have kDt : ∀ (m : SegalGamma) K, SSet.KanComplex (((D ⋙ truncation 2 1).obj m).obj K) :=
    fun m _ ↦ kD m _
  have hwt : ∀ m K, HigherCat.IsWeakEquivalence ((wt.app m).app K) := fun m K ↦
    (isWeakEquivalence_resolutionTruncation m K).comp (isWeakEquivalence_resolutionMap hμ m K)
  have hr' : ∀ m K, HigherCat.IsWeakEquivalence ((r'.app m).app K) := fun m K ↦
    (hr m K).comp (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app M m K)
  let uY := Canon.InjectiveReplacement.unit (linePair M')
  let ub := Canon.InjectiveReplacement.unit (linePair Bse)
  have hY : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj (linePair M')) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant (kanComplex_linePair kM)
  have hYb : Canon.IsInjectivelyFibrant (Canon.InjectiveReplacement.obj (linePair Bse)) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant (kanComplex_linePair kB)
  have hPF := isInjectivelyFibrant_pairResolved (unitLines (gammaUnit Ft)) hFV hFR
  have hP' := isInjectivelyFibrant_pairResolved (unitLines (gammaUnit F't)) hV hR
  let res := pairResolve (unitLines (gammaUnit Ft))
  let res' := pairResolve (unitLines (gammaUnit F't))
  let st : P' ⟶ symmMonoidalFun.resolution A₃ ⋙ truncation 2 1 :=
    c ≫ T₃ ≫ Functor.whiskerRight (symmMonoidalFun.strictify Z) (truncation 2 1)
  let x₀ := linePairMap st ≫ linePairMap wt ≫ uY
  let dY := linePairMap (d ≫ r') ≫ uY
  -- the given lines, read in the base, are those of the stabilised theory
  have hc : SameClass (linePairMap c ≫ x ≫ linePairMap (p ≫ r') ≫ uY) x₀ := by
    obtain ⟨e, he⟩ := hY (Canon.InjectiveReplacement.unit
        (linePair (symmMonoidalFun.resolution (n := 0 + 2) L))) inferInstance
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _)
      (linePairMap (resolutionMap (p ≫ r)) ≫ uY)
    have h₁ := Canon.mapSpace.π₀_mk_ofHom_comp_right hx e
    simp only [Category.assoc, he] at h₁
    rw [← Category.assoc (linePairMap (symmMonoidalFun.resolutionUnit L)), ← linePairMap_comp,
      resolutionUnit_comp_resolutionMap, ← Category.assoc (linePairMap _) (linePairMap _),
      ← linePairMap_comp, ← strictify_postcompObj, Category.assoc p r] at h₁
    have h₂ := sameClass_map_strictify (O := linePair) (fun φ ↦ linePairMap φ)
      (fun φ ψ ↦ linePairMap_comp φ ψ) (fun _ ↦ linePairMap_id)
      (fun φ k k' hφ ↦ isLevelwiseWeakEquivalence_linePairMap φ k k' hφ) hY uY hT
    rw [strictify_postcompObj μ ((truncationPrecomp T₃ A₃).app (op ⦋0⦌) Z),
      strictify_truncationPrecomp] at h₂
    refine (Canon.mapSpace.π₀_mk_ofHom_comp_left (linePairMap c) (h₁.trans h₂)).trans
      (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ?_)
    simp only [x₀, st, wt, linePairMap_comp, Category.assoc]
  have wdY : Canon.IsLevelwiseWeakEquivalence dY :=
    isLevelwiseWeakEquivalence_linePairMap_unit _ kFt kM fun m K ↦ (hd₁ m K).comp (hr' m K)
  obtain ⟨dh, hdh⟩ := exists_sameClass_comp_eq hY
    (isLevelwiseWeakEquivalence_pairResolve (unitLines (gammaUnit Ft)) hFV hFR) dY
  obtain ⟨κ, hκ⟩ := exists_sameClass_comp_eq hPF wdY res
  have hκd : SameClass (κ ≫ dh) (𝟙 _) := sameClass_of_precomp hY wdY (by
    rw [Category.comp_id, ← Category.assoc]
    exact (Canon.mapSpace.π₀_mk_ofHom_comp_right hκ dh).trans hdh)
  have : IsSplitMono (gammaUnit P') := isSplitMono_gammaUnit P'
  have := mono_unitLines (u := gammaUnit P')
  obtain ⟨a, ψ, hψ, hlift⟩ := exists_pairMap_sameClass (unitLines (gammaUnit Ft)) hFV hFR
    (unitLines (gammaUnit P')) (x₀ ≫ κ)
  let y := pairMap a ψ hψ
  have hy : SameClass (y ≫ dY) x₀ := by
    refine (Canon.mapSpace.π₀_mk_ofHom_comp_left y hdh).symm.trans ?_
    rw [← Category.assoc]
    refine (Canon.mapSpace.π₀_mk_ofHom_comp_right hlift dh).trans ?_
    rw [Category.assoc]
    exact (Canon.mapSpace.π₀_mk_ofHom_comp_left x₀ hκd).trans (by rw [Category.comp_id])
  refine ⟨a, ψ, hψ, ?_, ?_⟩
  · -- in the base
    obtain ⟨κb, hκb⟩ := exists_sameClass_comp_eq hYb
      (isLevelwiseWeakEquivalence_linePairMap_unit r' kB kM hr') ub
    have h₁ := Canon.mapSpace.π₀_mk_ofHom_comp_left (y ≫ linePairMap d) hκb
    have h₂ := Canon.mapSpace.π₀_mk_ofHom_comp_left (linePairMap c ≫ x ≫ linePairMap p) hκb
    have h₃ := Canon.mapSpace.π₀_mk_ofHom_comp_right (hy.trans hc.symm) κb
    simp only [dY, linePairMap_comp, Category.assoc] at h₁ h₂ h₃ ⊢
    exact h₁.symm.trans (h₃.trans h₂)
  -- in the model
  obtain ⟨σ, hσ⟩ := exists_sameClass_comp_eq hP'
    (isLevelwiseWeakEquivalence_linePairMap_unit wt kA kM hwt)
    (linePairMap (Functor.whiskerRight α (truncation 2 1)) ≫ res')
  have hωσ : SameClass (linePairMap (Functor.whiskerRight ω (truncation 2 1)) ≫ res')
      (dY ≫ σ) := by
    refine sameClass_of_precomp hP' (isLevelwiseWeakEquivalence_linePairMap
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
    have h := Canon.mapSpace.π₀_mk_ofHom_comp_left (linePairMap (Functor.whiskerRight
      (ι ≫ symmMonoidalFun.resolutionUnit A₃) (truncation 2 1))) hσ.symm
    simp only [← Category.assoc, ← linePairMap_comp] at h
    simp only [dY, ← Category.assoc, ← linePairMap_comp]
    simp only [Category.assoc] at e₁ e₂ ⊢
    rw [e₁, e₂]
    simpa only [Category.assoc] using h
  have hs : SameClass ((y ≫ linePairMap (Functor.whiskerRight ω (truncation 2 1))) ≫ res')
      (linePairMap (c ≫ T₃ ≫ Functor.whiskerRight (symmMonoidalFun.strictify Z ≫ α)
        (truncation 2 1)) ≫ res') := by
    rw [Category.assoc]
    refine (Canon.mapSpace.π₀_mk_ofHom_comp_left y hωσ).trans ?_
    rw [← Category.assoc]
    refine (Canon.mapSpace.π₀_mk_ofHom_comp_right hy σ).trans ?_
    have h := Canon.mapSpace.π₀_mk_ofHom_comp_left (linePairMap st) hσ
    simp only [x₀, st, linePairMap_comp, Functor.whiskerRight_comp, Category.assoc] at h ⊢
    exact h
  rw [linePairMap, linePairMap, pairMap_comp] at hs
  exact exists_pairHomotopy (unitLines (gammaUnit F't)) hV hR (unitLines (gammaUnit P')) _ _ hs

end Rows

end FusionFieldTheory.CosliceTwo
