import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf
import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf.Sanity

namespace SSet

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory Opposite ExcisivePresheafSanity

/-- Along `∅ ⟶ Δ⁰` into `N(0 < 1)`, a left Kan extension sends every vertex to a functor whose
value at the point is `0`: the empty colimit is the initial object.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem leftKan_initial {K : SSet.{0}} (hK : IsInitial K)
    (L : LeftKanExtension (hK.to Δ[0]) (nerve (Fin 2)))
    (v : ((ihom K).obj (nerve (Fin 2))) _⦋0⦌) :
    (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app _ (L.obj.app _ v) =
      nerveEquiv.symm 0 := by
  have h := leOfHom ((hoFunctorToFin2 (evPt 0)).map L.adj.counit.base)
  change nerveEquiv ((evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong _ _ ≫ L.obj))) ≤
    nerveEquiv ((evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt))) at h
  have hv : (restrictAlong (hK.to Δ[0]) (nerve (Fin 2))).app _ (constPt 0) = v :=
    (subsingleton_of_isTerminal (isTerminalIhomOfIsInitial hK _) ⦋0⦌).elim _ _
  have e₁ : (evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong (hK.to Δ[0]) (nerve (Fin 2)) ≫ L.obj)) =
        (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app _ (L.obj.app _ v) := by
    rw [evPt_homEquiv', ← hv]
    rfl
  have e₀ : (evPt 0).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt)) =
      nerveEquiv.symm 0 :=
    (evPt_homEquiv' 0 _).trans (evalAt_constPt 0)
  rw [e₁, e₀, Equiv.apply_symm_apply] at h
  apply nerveEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact le_antisymm h (Fin.zero_le _)

/-- Along `∅ ⟶ Δ⁰` into `N(0 < 1)`, a right Kan extension sends every vertex to a functor whose
value at the point is `1`: the empty limit is the final object.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem rightKan_initial {K : SSet.{0}} (hK : IsInitial K)
    (R : RightKanExtension (hK.to Δ[0]) (nerve (Fin 2)))
    (v : ((ihom K).obj (nerve (Fin 2))) _⦋0⦌) :
    (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app _ (R.obj.app _ v) =
      nerveEquiv.symm 1 := by
  have h := leOfHom ((hoFunctorToFin2 (evPt 1)).map R.adj.unit.base)
  change nerveEquiv ((evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt))) ≤
    nerveEquiv ((evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong _ _ ≫ R.obj))) at h
  have hv : (restrictAlong (hK.to Δ[0]) (nerve (Fin 2))).app _ (constPt 1) = v :=
    (subsingleton_of_isTerminal (isTerminalIhomOfIsInitial hK _) ⦋0⦌).elim _ _
  have e₀ : (evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _
      (restrictAlong (hK.to Δ[0]) (nerve (Fin 2)) ≫ R.obj)) =
        (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app _ (R.obj.app _ v) := by
    rw [evPt_homEquiv', ← hv]
    rfl
  have e₁ : (evPt 1).app (op ⦋0⦌) (SimplicialCategory.homEquiv' _ _ (𝟙 FunPt)) =
      nerveEquiv.symm 1 :=
    (evPt_homEquiv' 1 _).trans (evalAt_constPt 1)
  rw [e₀, e₁, Equiv.apply_symm_apply] at h
  apply nerveEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact le_antisymm (Fin.le_last _) h

/-- Along `∅ ⟶ Δ⁰` into `N(0 < 1)`, a left Kan extension sends every vertex to the constant
functor at `0`.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem LeftKanExtension.obj_app_of_isInitial {K : SSet.{0}} (hK : IsInitial K)
    (L : LeftKanExtension (hK.to Δ[0]) (nerve (Fin 2))) (v) :
    L.obj.app _ v =
      diagramVertex (const (nerveEquiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) := by
  have hinv : evalAt (K := Δ[0]) (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0) ≫
      curry (snd _ _) = 𝟙 FunPt := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_id_eq_ev, evalAt,
      ← Category.assoc]
    conv_rhs => rw [← Category.id_comp ((ihom.ev Δ[0]).app (nerve (Fin 2)))]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
  have hinj : ∀ a b : FunPt _⦋0⦌,
      (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app _ a =
        (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app _ b → a = b := by
    intro a b hab
    have ha : (evalAt (K := Δ[0]) (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0) ≫
        curry (snd _ _)).app _ a = a := by rw [hinv]; rfl
    have hb : (evalAt (K := Δ[0]) (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0) ≫
        curry (snd _ _)).app _ b = b := by rw [hinv]; rfl
    rw [← ha, ← hb]
    exact congrArg ((curry (snd (Δ[0] : SSet.{0}) (nerve (Fin 2)))).app _) hab
  exact hinj _ _ ((leftKan_initial hK L v).trans (evalAt_constPt 0).symm)

/-- Along `∅ ⟶ Δ⁰` into `N(0 < 1)`, a right Kan extension sends every vertex to the constant
functor at `1`.
Catalogue: ht-not-left-and-right-kan-extension. -/
theorem RightKanExtension.obj_app_of_isInitial {K : SSet.{0}} (hK : IsInitial K)
    (R : RightKanExtension (hK.to Δ[0]) (nerve (Fin 2))) (v) :
    R.obj.app _ v =
      diagramVertex (const (nerveEquiv.symm 1) : (Δ[0] : SSet.{0}) ⟶ nerve (Fin 2)) := by
  have hinv : evalAt (K := Δ[0]) (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0) ≫
      curry (snd _ _) = 𝟙 FunPt := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, whiskerLeft_snd, uncurry_id_eq_ev, evalAt,
      ← Category.assoc]
    conv_rhs => rw [← Category.id_comp ((ihom.ev Δ[0]).app (nerve (Fin 2)))]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
  have hinj : ∀ a b : FunPt _⦋0⦌,
      (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app _ a =
        (evalAt (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0)).app _ b → a = b := by
    intro a b hab
    have ha : (evalAt (K := Δ[0]) (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0) ≫
        curry (snd _ _)).app _ a = a := by rw [hinv]; rfl
    have hb : (evalAt (K := Δ[0]) (nerve (Fin 2)) (stdSimplex.obj₀Equiv.symm 0) ≫
        curry (snd _ _)).app _ b = b := by rw [hinv]; rfl
    rw [← ha, ← hb]
    exact congrArg ((curry (snd (Δ[0] : SSet.{0}) (nerve (Fin 2)))).app _) hab
  exact hinj _ _ ((rightKan_initial hK R v).trans (evalAt_constPt 1).symm)

end SSet
