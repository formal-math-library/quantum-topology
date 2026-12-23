import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CarriedArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaCovers
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.SnakeFold

/-!
# Snakes of arrows of points

In a Segal diagram over Segal's category, two arrows over the merges of three entries whose
images between the folds have the arrows of two morphisms with invertible composite, and which
become, entry by entry, an isomorphism and an arrow into or out of no entries up to isomorphisms,
leave an invertible arrow in the middle of a snake of the arrows of pairs.

## Main definitions and results

* `HigherCat.GammaFibred.exists_isIso_middle_points`,
  `HigherCat.GammaFibred.exists_isIso_middle_points'`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

open Fam Mor

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})}

variable (hA : IsSegalDiagram A)

/-- The functor of a map of finite pointed sets on points of rows. -/
noncomputable abbrev rowPushFun {q q' : SegalGamma} (f : q ⟶ q') (n : SimplexCategoryᵒᵖ) :
    HoPoint (hA.row q n) ⥤ HoPoint (hA.row q' n) :=
  ((hoFunctor hA).map (Prod.mkHom f (𝟙 _) : (q, n) ⟶ (q', n))).toFunctor

variable {N : ℕ} {x₁ x₂ : (hoFunctor hA).obj (((1 : ℕ) : SegalGamma), op ⦋N⦌)}
  {z₁ z₂ : HoPoint (hA.row ((2 : ℕ) : SegalGamma) (op ⦋N⦌))}
  {o₁ o₂ : HoPoint (hA.row ((0 : ℕ) : SegalGamma) (op ⦋N⦌))}
  {u₁ : x₁ ⟶ entry (P := hoFunctor hA) (k := 2) (n := op ⦋N⦌) z₁ 0}
  {u₂ : x₂ ⟶ entry (P := hoFunctor hA) (k := 2) (n := op ⦋N⦌) z₁ 1}
  {capE : fold (P := hoFunctor hA) (k := 2) (n := op ⦋N⦌) z₁ ⟶
    fold (P := hoFunctor hA) (k := 0) (n := op ⦋N⦌) o₁}
  {cupE : fold (P := hoFunctor hA) (k := 0) (n := op ⦋N⦌) o₂ ⟶
    fold (P := hoFunctor hA) (k := 2) (n := op ⦋N⦌) z₂}
  {w₁ : entry (P := hoFunctor hA) (k := 2) (n := op ⦋N⦌) z₂ 0 ⟶ x₂}
  {w₂ : entry (P := hoFunctor hA) (k := 2) (n := op ⦋N⦌) z₂ 1 ⟶ x₁}
  [IsIso u₁] [IsIso u₂] [IsIso w₁] [IsIso w₂]
  {z : HoPoint (hA.row ((1 + 2 : ℕ) : SegalGamma) (op ⦋N⦌))}
  {y₁ y₂ M₁ M₂ Z₁ Z₂ : HoPoint (hA.row ((2 : ℕ) : SegalGamma) (op ⦋N⦌))}
  {A₀ B₀ C₀ D₀ A₁ B₁ C₁ D₁ : HoPoint (hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌))}

/-- **Two faces leave an invertible middle of the first snake.** -/
theorem exists_isIso_middle_points
    (hM₁ : (rowPushFun hA (SegalGamma.merge 1 2) (op ⦋N⦌)).obj z = M₁)
    (hM₂ : (rowPushFun hA (SegalGamma.merge 2 1) (op ⦋N⦌)).obj z = M₂)
    (hZ₂ : (rowPushFun hA (SegalGamma.collapseRight 1 2) (op ⦋N⦌)).obj z = Z₂)
    (hZ₁ : (rowPushFun hA (SegalGamma.collapseLeft 2 1) (op ⦋N⦌)).obj z = Z₁)
    (e₁ : y₁ ⟶ M₁) (e₂ : M₂ ⟶ y₂)
    {P₀ P₁ P₂ : HoPoint (hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌))} (f₁ : P₀ ⟶ P₁) (f₂ : P₁ ⟶ P₂)
    (hiso : IsIso (f₁ ≫ f₂))
    (hf : HoPoint.arrow ((rowPushFun hA (SegalGamma.foldMorphism 2) (op ⦋N⦌)).map e₁) =
      HoPoint.arrow f₁)
    (hg : HoPoint.arrow ((rowPushFun hA (SegalGamma.foldMorphism 2) (op ⦋N⦌)).map e₂) =
      HoPoint.arrow f₂)
    (h₀ : IsIso ((rowPushFun hA (SegalGamma.segalMorphism 2 0) (op ⦋N⦌)).map e₁))
    (h₁ : IsIso ((rowPushFun hA (SegalGamma.segalMorphism 2 1) (op ⦋N⦌)).map e₂))
    (g : Z₂ ⟶ z₂) [IsIso g] (g' : Z₁ ⟶ z₁) [IsIso g']
    (E : A₀ ⟶ C₀) (G : C₀ ⟶ D₀) (H : A₀ ⟶ B₀) [IsIso H] (K : B₀ ⟶ D₀) (sq : E ≫ G = H ≫ K)
    (hE : HoPoint.arrow ((rowPushFun hA (SegalGamma.segalMorphism 2 1) (op ⦋N⦌)).map e₁) =
      HoPoint.arrow E)
    (hG : HoPoint.arrow ((rowPushFun hA (SegalGamma.foldMorphism 2) (op ⦋N⦌)).map g) =
      HoPoint.arrow G)
    (hK : HoPoint.arrow (hZ := hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌)) cupE = HoPoint.arrow K)
    (E' : A₁ ⟶ C₁) (G' : A₁ ⟶ B₁) (H' : D₁ ⟶ C₁) [IsIso H'] (K' : B₁ ⟶ D₁)
    (sq' : E' = G' ≫ K' ≫ H')
    (hE' : HoPoint.arrow ((rowPushFun hA (SegalGamma.segalMorphism 2 0) (op ⦋N⦌)).map e₂) =
      HoPoint.arrow E')
    (hG' : HoPoint.arrow ((rowPushFun hA (SegalGamma.foldMorphism 2) (op ⦋N⦌)).map g') =
      HoPoint.arrow G')
    (hK' : HoPoint.arrow (hZ := hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌)) capE = HoPoint.arrow K') :
    ∃ b, (chains hA).IsIso (n := N) b ∧ (chains hA).src b = ofPoint x₂ ∧
      (chains hA).tgt b = ofPoint x₂ ∧
      let D := foldPairing (hasSegalEquivalences_hoFunctor hA) u₁ u₂ capE cupE w₁ w₂
      ∀ g g', (chains hA).IsIso ((chains hA).comp ((chains hA).comp
        ((chains hA).tenM ((chains hA).one D.X) D.T)
        ((chains hA).tenM ((chains hA).one D.X)
          ((chains hA).tenM b ((chains hA).one D.X))) g)
        ((chains hA).tenM D.S ((chains hA).one D.X)) g') := by
  subst hM₁ hM₂ hZ₂ hZ₁
  have eA : A₀ = (rowPushFun hA (SegalGamma.segalMorphism 2 1) (op ⦋N⦌)).obj y₁ :=
    HoPoint.eq_of_arrow_eq_left (f := E)
      (g := (rowPushFun hA (SegalGamma.segalMorphism 2 1) (op ⦋N⦌)).map e₁) hE.symm
  have eB : (rowPushFun hA (SegalGamma.foldMorphism 0) (op ⦋N⦌)).obj o₂ = B₀ :=
    HoPoint.eq_of_arrow_eq_left hK
  have eC : C₁ = (rowPushFun hA (SegalGamma.segalMorphism 2 0) (op ⦋N⦌)).obj y₂ :=
    HoPoint.eq_of_arrow_eq_right (f := E')
      (g := (rowPushFun hA (SegalGamma.segalMorphism 2 0) (op ⦋N⦌)).map e₂) hE'.symm
  have eD : (rowPushFun hA (SegalGamma.foldMorphism 0) (op ⦋N⦌)).obj o₁ = D₁ :=
    HoPoint.eq_of_arrow_eq_right hK'
  have iH : IsIso (eqToHom eA.symm ≫ H ≫ eqToHom eB.symm) := inferInstance
  have iH' : IsIso (eqToHom eD ≫ H' ≫ eqToHom eC) := inferInstance
  have hi : ∀ {k : ℕ} {p q : HoPoint (hA.row (k : SegalGamma) (op ⦋N⦌))} (v : p ⟶ q), IsIso v →
      @IsIso ((hoFunctor hA).obj ((k : SegalGamma), op ⦋N⦌))
        ((hoFunctor hA).obj ((k : SegalGamma), op ⦋N⦌)).str p q v := fun _ h => h
  have := hi (p := rightBlock (P := hoFunctor hA) (n := op ⦋N⦌) (k := 1) (l := 2) z) g ‹_›
  have := hi (p := leftBlock (P := hoFunctor hA) (n := op ⦋N⦌) (k := 2) (l := 1) z) g' ‹_›
  obtain ⟨b₀, hb₀, _⟩ : ∃ v : entry (P := hoFunctor hA) (n := op ⦋N⦌) (k := 2) y₁ 1 ⟶
      fold (P := hoFunctor hA) (n := op ⦋N⦌) (k := 0) o₂,
      HoPoint.arrow (hZ := hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌)) v = HoPoint.arrow H ∧
        IsIso v :=
    ⟨_, (HoPoint.arrow_eqToHom_comp _ _).trans (HoPoint.arrow_comp_eqToHom H eB.symm),
      hi (eqToHom eA.symm ≫ H ≫ eqToHom eB.symm) iH⟩
  obtain ⟨d₀, hd₀, _⟩ : ∃ v : fold (P := hoFunctor hA) (n := op ⦋N⦌) (k := 0) o₁ ⟶
      entry (P := hoFunctor hA) (n := op ⦋N⦌) (k := 2) y₂ 0,
      HoPoint.arrow (hZ := hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌)) v = HoPoint.arrow H' ∧
        IsIso v :=
    ⟨_, (HoPoint.arrow_eqToHom_comp _ _).trans (HoPoint.arrow_comp_eqToHom H' eC),
      hi (eqToHom eD ≫ H' ≫ eqToHom eC) iH'⟩
  refine exists_isIso_middle (hasSegalEquivalences_hoFunctor hA) z u₁ u₂ capE cupE w₁ w₂ e₁ e₂
    ?_ h₀ h₁ g b₀ ?_ g' d₀ ?_
  · exact HoPoint.isIso_of_arrow_eq
      (HoPoint.arrow_comp_congr (f' := f₁) (g' := f₂) hf
        ((HoPoint.arrow_eqToHom_comp _ _).trans hg))
  · refine HoPoint.arrow_injective ?_
    refine (HoPoint.arrow_comp_congr (f' := E) (g' := G) hE
      ((HoPoint.arrow_eqToHom_comp _ _).trans hG)).trans ?_
    rw [sq]
    exact HoPoint.arrow_comp_congr hb₀.symm hK.symm
  · refine HoPoint.arrow_injective ?_
    refine ((HoPoint.arrow_eqToHom_comp _ _).trans hE').trans ?_
    rw [sq']
    exact HoPoint.arrow_comp_congr hG'.symm (HoPoint.arrow_comp_congr hK'.symm hd₀.symm)

/-- **Two faces leave an invertible middle of the second snake.** -/
theorem exists_isIso_middle_points'
    (hM₁ : (rowPushFun hA (SegalGamma.merge 2 1) (op ⦋N⦌)).obj z = M₁)
    (hM₂ : (rowPushFun hA (SegalGamma.merge 1 2) (op ⦋N⦌)).obj z = M₂)
    (hZ₂ : (rowPushFun hA (SegalGamma.collapseLeft 2 1) (op ⦋N⦌)).obj z = Z₂)
    (hZ₁ : (rowPushFun hA (SegalGamma.collapseRight 1 2) (op ⦋N⦌)).obj z = Z₁)
    (e₁ : y₁ ⟶ M₁) (e₂ : M₂ ⟶ y₂)
    {P₀ P₁ P₂ : HoPoint (hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌))} (f₁ : P₀ ⟶ P₁) (f₂ : P₁ ⟶ P₂)
    (hiso : IsIso (f₁ ≫ f₂))
    (hf : HoPoint.arrow ((rowPushFun hA (SegalGamma.foldMorphism 2) (op ⦋N⦌)).map e₁) =
      HoPoint.arrow f₁)
    (hg : HoPoint.arrow ((rowPushFun hA (SegalGamma.foldMorphism 2) (op ⦋N⦌)).map e₂) =
      HoPoint.arrow f₂)
    (h₀ : IsIso ((rowPushFun hA (SegalGamma.segalMorphism 2 1) (op ⦋N⦌)).map e₁))
    (h₁ : IsIso ((rowPushFun hA (SegalGamma.segalMorphism 2 0) (op ⦋N⦌)).map e₂))
    (g : Z₂ ⟶ z₂) [IsIso g] (g' : Z₁ ⟶ z₁) [IsIso g']
    (E : A₀ ⟶ C₀) (G : C₀ ⟶ D₀) (H : A₀ ⟶ B₀) [IsIso H] (K : B₀ ⟶ D₀) (sq : E ≫ G = H ≫ K)
    (hE : HoPoint.arrow ((rowPushFun hA (SegalGamma.segalMorphism 2 0) (op ⦋N⦌)).map e₁) =
      HoPoint.arrow E)
    (hG : HoPoint.arrow ((rowPushFun hA (SegalGamma.foldMorphism 2) (op ⦋N⦌)).map g) =
      HoPoint.arrow G)
    (hK : HoPoint.arrow (hZ := hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌)) cupE = HoPoint.arrow K)
    (E' : A₁ ⟶ C₁) (G' : A₁ ⟶ B₁) (H' : D₁ ⟶ C₁) [IsIso H'] (K' : B₁ ⟶ D₁)
    (sq' : E' = G' ≫ K' ≫ H')
    (hE' : HoPoint.arrow ((rowPushFun hA (SegalGamma.segalMorphism 2 1) (op ⦋N⦌)).map e₂) =
      HoPoint.arrow E')
    (hG' : HoPoint.arrow ((rowPushFun hA (SegalGamma.foldMorphism 2) (op ⦋N⦌)).map g') =
      HoPoint.arrow G')
    (hK' : HoPoint.arrow (hZ := hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌)) capE = HoPoint.arrow K') :
    ∃ b, (chains hA).IsIso (n := N) b ∧ (chains hA).src b = ofPoint x₁ ∧
      (chains hA).tgt b = ofPoint x₁ ∧
      let D := foldPairing (hasSegalEquivalences_hoFunctor hA) u₁ u₂ capE cupE w₁ w₂
      ∀ g g', (chains hA).IsIso ((chains hA).comp ((chains hA).comp
        ((chains hA).tenM D.T ((chains hA).one D.Y))
        ((chains hA).tenM ((chains hA).tenM ((chains hA).one D.Y) b)
          ((chains hA).one D.Y)) g)
        ((chains hA).tenM ((chains hA).one D.Y) D.S) g') := by
  subst hM₁ hM₂ hZ₂ hZ₁
  have eA : A₀ = (rowPushFun hA (SegalGamma.segalMorphism 2 0) (op ⦋N⦌)).obj y₁ :=
    HoPoint.eq_of_arrow_eq_left (f := E)
      (g := (rowPushFun hA (SegalGamma.segalMorphism 2 0) (op ⦋N⦌)).map e₁) hE.symm
  have eB : (rowPushFun hA (SegalGamma.foldMorphism 0) (op ⦋N⦌)).obj o₂ = B₀ :=
    HoPoint.eq_of_arrow_eq_left hK
  have eC : C₁ = (rowPushFun hA (SegalGamma.segalMorphism 2 1) (op ⦋N⦌)).obj y₂ :=
    HoPoint.eq_of_arrow_eq_right (f := E')
      (g := (rowPushFun hA (SegalGamma.segalMorphism 2 1) (op ⦋N⦌)).map e₂) hE'.symm
  have eD : (rowPushFun hA (SegalGamma.foldMorphism 0) (op ⦋N⦌)).obj o₁ = D₁ :=
    HoPoint.eq_of_arrow_eq_right hK'
  have iH : IsIso (eqToHom eA.symm ≫ H ≫ eqToHom eB.symm) := inferInstance
  have iH' : IsIso (eqToHom eD ≫ H' ≫ eqToHom eC) := inferInstance
  have hi : ∀ {k : ℕ} {p q : HoPoint (hA.row (k : SegalGamma) (op ⦋N⦌))} (v : p ⟶ q), IsIso v →
      @IsIso ((hoFunctor hA).obj ((k : SegalGamma), op ⦋N⦌))
        ((hoFunctor hA).obj ((k : SegalGamma), op ⦋N⦌)).str p q v := fun _ h => h
  have := hi (p := leftBlock (P := hoFunctor hA) (n := op ⦋N⦌) (k := 2) (l := 1) z) g ‹_›
  have := hi (p := rightBlock (P := hoFunctor hA) (n := op ⦋N⦌) (k := 1) (l := 2) z) g' ‹_›
  obtain ⟨b₀, hb₀, _⟩ : ∃ v : entry (P := hoFunctor hA) (n := op ⦋N⦌) (k := 2) y₁ 0 ⟶
      fold (P := hoFunctor hA) (n := op ⦋N⦌) (k := 0) o₂,
      HoPoint.arrow (hZ := hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌)) v = HoPoint.arrow H ∧
        IsIso v :=
    ⟨_, (HoPoint.arrow_eqToHom_comp _ _).trans (HoPoint.arrow_comp_eqToHom H eB.symm),
      hi (eqToHom eA.symm ≫ H ≫ eqToHom eB.symm) iH⟩
  obtain ⟨d₀, hd₀, _⟩ : ∃ v : fold (P := hoFunctor hA) (n := op ⦋N⦌) (k := 0) o₁ ⟶
      entry (P := hoFunctor hA) (n := op ⦋N⦌) (k := 2) y₂ 1,
      HoPoint.arrow (hZ := hA.row ((1 : ℕ) : SegalGamma) (op ⦋N⦌)) v = HoPoint.arrow H' ∧
        IsIso v :=
    ⟨_, (HoPoint.arrow_eqToHom_comp _ _).trans (HoPoint.arrow_comp_eqToHom H' eC),
      hi (eqToHom eD ≫ H' ≫ eqToHom eC) iH'⟩
  refine exists_isIso_middle' (hasSegalEquivalences_hoFunctor hA) z u₁ u₂ capE cupE w₁ w₂ e₁ e₂
    ?_ h₀ h₁ g b₀ ?_ g' d₀ ?_
  · exact HoPoint.isIso_of_arrow_eq
      (HoPoint.arrow_comp_congr (f' := f₁) (g' := f₂) hf
        ((HoPoint.arrow_eqToHom_comp _ _).trans hg))
  · refine HoPoint.arrow_injective ?_
    refine (HoPoint.arrow_comp_congr (f' := E) (g' := G) hE
      ((HoPoint.arrow_eqToHom_comp _ _).trans hG)).trans ?_
    rw [sq]
    exact HoPoint.arrow_comp_congr hb₀.symm hK.symm
  · refine HoPoint.arrow_injective ?_
    refine ((HoPoint.arrow_eqToHom_comp _ _).trans hE').trans ?_
    rw [sq']
    exact HoPoint.arrow_comp_congr hG'.symm (HoPoint.arrow_comp_congr hK'.symm hd₀.symm)

end HigherCat.GammaFibred
