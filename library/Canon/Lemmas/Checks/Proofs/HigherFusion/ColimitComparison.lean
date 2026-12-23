import Canon.Lemmas.Checks.Proofs.HigherFusion.ColimitComparison.Adjoints
import Canon.Lemmas.Checks.Proofs.HigherFusion.ColimitComparison.Transformations
import Canon.Lemmas.HigherCat.EvaluationInvertible
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.DegenerateSides

/-!
# Comparisons out of a colimit

In a complete 2-fold Segal space let `c` be a colimit cocone and `d` a cocone, and let `T` be a
transformation from `c` to `d` that is invertible on their diagrams. The component of `T` at the
tip, the comparison of the colimit with the tip of `d`, is invertible exactly when `d` is a colimit
cocone. For the image of a colimit cocone under a functor this is the test that the functor
preserves the colimit.

## Main results

* `Checks.ColimitComparison.isColimitCocone_iff_isIso_tip`
-/

noncomputable section

open CategoryTheory Simplicial Opposite Limits HigherCat HigherFusion HigherFusion.SplitColimits
open HigherCat.NUpleSimplicialSpace (objMap homSpaceMap)

namespace Checks.ColimitComparison

section Transformations

variable {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y) {A B : Type}
  [SmallCategory A] [SmallCategory B]

include hY

/-- An arrow between diagrams whose restriction is invertible in the homotopy category is constant
on the restriction, up to homotopy. -/
theorem exists_constant (F : A ⥤ B) {c d : CoherentMap (chainShape B) Y}
    (a : ((coherentHom (𝟭 _) (chainShape B) Y).homSpace (functorObj c) (functorObj d)).Obj)
    (ha : IsIso ((hoCat.map (restrictDiagrams (chainShapeMap F) Y)).map (hoCat.homMk a))) :
    ∃ D, SSet.π₀.mk (pull (chainShapeMap (F.prod (𝟭 (Fin 2))))
        (diagram (NUpleSimplicialSpace.arrowVertex a))) =
      SSet.π₀.mk (pull (chainShapeMap (CategoryTheory.Prod.fst A (Fin 2))) D) := by
  have : IsIso (hoCat.homMk (objMap (homSpaceMap (restrictDiagrams (chainShapeMap F) Y)
      (functorObj c) (functorObj d)) a)) := (hoCat.map_map_homMk _ a) ▸ ha
  obtain ⟨z, hz⟩ := BraidedDualizability.FFT.exists_π₀_arrowVertex_eq_σ
    (FunctorSpace.isCompleteNFoldSegal_diagrams hY (chainShape A))
    (objMap (homSpaceMap (restrictDiagrams (chainShapeMap F) Y) _ _) a)
  refine ⟨pull (objectShape A) z, ?_⟩
  refine (congrArg SSet.π₀.mk (diagram_map F _)).symm.trans
    (Eq.trans ?_ (congrArg SSet.π₀.mk (diagram_σ z)))
  refine Eq.trans (congrArg SSet.π₀.mk (congrArg (pull (transformationShape A)) ?_))
    (π₀_pull_congr (transformationShape A) hz)
  exact (congrArg (fun t => t.app (op ⦋0⦌) a) (NUpleSimplicialSpace.homSpaceMap_app_comp_fst
    (restrictDiagrams (chainShapeMap F) Y) _ _ _)).symm

omit hY in
/-- The ends of the diagram of an arrow between two diagrams are homotopic to these. -/
theorem π₀_pull_diagram {c d : CoherentMap (chainShape B) Y}
    (a : ((coherentHom (𝟭 _) (chainShape B) Y).homSpace (functorObj c) (functorObj d)).Obj)
    (v : Fin 2) :
    SSet.π₀.mk (pull (chainShapeMap (CategoryTheory.Prod.sectL B v))
      (diagram (NUpleSimplicialSpace.arrowVertex a))) = SSet.π₀.mk (![c, d] v) := by
  refine (congrArg SSet.π₀.mk (diagram_end _ v)).trans ?_
  fin_cases v
  · exact (π₀_pull_congr (objectShape B)
      (NUpleSimplicialSpace.π₀_mk_source_homSpaceFst _ _ _ _ a)).trans
        (congrArg SSet.π₀.mk (pull_objZero c))
  · exact (π₀_pull_congr (objectShape B)
      (NUpleSimplicialSpace.π₀_mk_target_homSpaceFst _ _ _ _ a)).trans
        (congrArg SSet.π₀.mk (pull_objZero d))

/-- **The source and the target of a transformation that is invertible on a diagram and at a
terminal object are universal relative to the diagram together.** -/
theorem isColimitCocone_iff_of_isIso {t : B} (ht : IsTerminal t) (F : A ⥤ B)
    {c d : CoherentMap (chainShape B) Y}
    (T : hoCat.mk (X := coherentHom (𝟭 _) (chainShape B) Y) (functorObj c) ⟶
      hoCat.mk (functorObj d))
    (hF : IsIso ((hoCat.map (restrictDiagrams (chainShapeMap F) Y)).map T))
    (hT : IsIso ((hoCat.map (evalChain t Y)).map T)) :
    IsColimitCocone (chainShapeMap F) c ↔ IsColimitCocone (chainShapeMap F) d := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice
    (FunctorSpace.isCompleteNFoldSegal_diagrams hY (chainShape B))).1 T
  let e := evalChain (⟨⟨⟩⟩ : Discrete PUnit.{1}) Y
  obtain ⟨D, hD⟩ := exists_constant hY F a hF
  obtain ⟨x, hx⟩ := exists_constant hY (Functor.fromPUnit.{0} t) a (by
    have := isEquivalence_map_of_levels e (isNFoldSegal_coherentHom hY _)
      (isCompleteNFoldSegal_replacement hY).1 (isWeakEquivalence_evalPointed _ hY)
    refine (isIso_iff_of_reflects_iso _ (hoCat.map e)).1 ?_
    have key : ∀ f : coherentHom (𝟭 _) (chainShape B) Y ⟶ _,
        f = restrictDiagrams (chainShapeMap (Functor.fromPUnit.{0} t)) Y ≫ e →
        IsIso ((hoCat.map f).map (hoCat.homMk a)) → IsIso ((hoCat.map e).map
          ((hoCat.map (restrictDiagrams (chainShapeMap (Functor.fromPUnit.{0} t)) Y)).map
            (hoCat.homMk a))) := by
      rintro _ rfl h
      rw [hoCat.map_comp] at h
      exact h
    exact key _ (evalChain_restrict (Functor.fromPUnit.{0} t) ⟨⟨⟩⟩).symm hT)
  have h := isColimitCocone_end_iff hY ht F _ D hD x hx
  rwa [isColimitCocone_iff_of_π₀ hY _ (π₀_pull_diagram a 0),
    isColimitCocone_iff_of_π₀ hY _ (π₀_pull_diagram a 1)] at h

end Transformations

/-- Universal arrows from isomorphic objects to a functor have isomorphic targets. -/
theorem exists_iso_of_universal {C D : Type*} [Category* C] [Category* D] (K : C ⥤ D) {P Q : D}
    {x y : C} (l : P ⟶ K.obj x) (m : Q ⟶ K.obj y)
    (hl : ∀ z, Function.Bijective fun τ : x ⟶ z => l ≫ K.map τ)
    (hm : ∀ z, Function.Bijective fun τ : y ⟶ z => m ≫ K.map τ) (t : P ⟶ Q) [IsIso t] :
    ∃ τ : x ⟶ y, IsIso τ ∧ l ≫ K.map τ = t ≫ m := by
  obtain ⟨τ, hτ⟩ := (hl y).2 (t ≫ m)
  obtain ⟨σ, hσ⟩ := (hm x).2 (inv t ≫ l)
  dsimp only at hτ hσ
  refine ⟨τ, ⟨σ, (hl x).1 ?_, (hm y).1 ?_⟩, hτ⟩
  · simp [reassoc_of% hτ, hσ]
  · simp [reassoc_of% hσ, hτ]

section Cocones

variable {Y : NUpleSimplicialSpace.{0} 2} (hY : IsCompleteNFoldSegal Y) {J : Type}
  [SmallCategory J]

include hY

/-- A transformation from a colimit cocone to a constant diagram is determined by its restriction
to the diagram. -/
theorem restrict_injective {S' S : NUpleSimplicialSpace.{0} 2} {i : S' ⟶ S} {c : CoherentMap S Y}
    (hc : IsColimitCocone i c) (y : hoCat Y) :
    Function.Injective ((hoCat.map (restrictDiagrams i Y)).map :
      (hoCat.mk (functorObj c) ⟶ (constantDiagrams hY S).obj y) → _) := by
  obtain ⟨y, rfl⟩ : ∃ y' : Y.Obj, hoCat.mk y' = y := ⟨y.as, rfl⟩
  obtain ⟨e⟩ := nonempty_constantDiagrams_iso hY (S := S) y
  refine fun f g h => (cancel_mono e.hom).1 ((bijective_restrict_map hY hc y).1 ?_)
  have h' := congrArg (· ≫ (hoCat.map (restrictDiagrams i Y)).map e.hom) h
  simpa only [← Functor.map_comp] using h'

/-- A transformation between colimit cocones that is invertible on their diagrams is invertible at
the tip. -/
theorem isIso_tip {c d : CoherentMap (chainShape (WithTerminal J)) Y}
    (hc : IsColimitCocone (chainShapeMap (WithTerminal.incl (C := J))) c)
    (hd : IsColimitCocone (chainShapeMap (WithTerminal.incl (C := J))) d)
    (T : hoCat.mk (X := coherentHom (𝟭 _) (chainShape (WithTerminal J)) Y) (functorObj c) ⟶
      hoCat.mk (functorObj d))
    (hT : IsIso ((hoCat.map (restrictDiagrams (chainShapeMap WithTerminal.incl) Y)).map T)) :
    IsIso ((hoCat.map (evalChain WithTerminal.star Y)).map T) := by
  let ev := hoCat.map (evalChain (WithTerminal.star : WithTerminal J) Y)
  let res := hoCat.map (restrictDiagrams (chainShapeMap (WithTerminal.incl (C := J))) Y)
  let K := constantDiagrams hY (chainShape (WithTerminal J))
  let ι : K ⋙ res ≅ constantDiagrams hY (chainShape J) := constantDiagramsRestrictIso hY _
  obtain ⟨x, lam, hlam, hx⟩ := exists_colimit_leg hY hc
  obtain ⟨y, mu, hmu, hy⟩ := exists_colimit_leg hY hd
  have hT' : IsIso (res.map T) := hT
  obtain ⟨τ, hτ, h⟩ := exists_iso_of_universal _ (res.map lam ≫ ι.hom.app x)
    (res.map mu ≫ ι.hom.app y) hx hy (res.map T)
  have h' : lam ≫ K.map τ = T ≫ mu := restrict_injective hY hc y (by
    change res.map _ = res.map _
    rw [← cancel_mono (ι.hom.app y), res.map_comp, res.map_comp, Category.assoc, Category.assoc]
    exact (congrArg (res.map lam ≫ ·) (ι.hom.naturality τ)).trans
      ((Category.assoc _ _ _).symm.trans h))
  have e : ev.map lam ≫ ev.map (K.map τ) = ev.map T ≫ ev.map mu := by
    rw [← ev.map_comp, h', ev.map_comp]
  have : IsIso (ev.map mu) := hmu
  have : IsIso (ev.map lam) := hlam
  have : IsIso (ev.map T ≫ ev.map mu) := e ▸ inferInstance
  exact IsIso.of_isIso_comp_right (ev.map T) (ev.map mu)

/-- **A comparison out of a colimit is invertible exactly when its target is a colimit.** The
transformation `T` from the colimit cocone `c` to the cocone `d` is invertible on their diagrams. -/
theorem isColimitCocone_iff_isIso_tip {c d : CoherentMap (chainShape (WithTerminal J)) Y}
    (hc : IsColimitCocone (chainShapeMap (WithTerminal.incl (C := J))) c)
    (T : hoCat.mk (X := coherentHom (𝟭 _) (chainShape (WithTerminal J)) Y) (functorObj c) ⟶
      hoCat.mk (functorObj d))
    (hT : IsIso ((hoCat.map (restrictDiagrams (chainShapeMap WithTerminal.incl) Y)).map T)) :
    IsColimitCocone (chainShapeMap (WithTerminal.incl (C := J))) d ↔
      IsIso ((hoCat.map (evalChain WithTerminal.star Y)).map T) :=
  ⟨fun hd => isIso_tip hY hc hd T hT, fun h =>
    (isColimitCocone_iff_of_isIso hY WithTerminal.starTerminal WithTerminal.incl T hT h).1 hc⟩

end Cocones

end Checks.ColimitComparison
