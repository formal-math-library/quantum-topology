import Canon.Bridge.Proofs.FactorizationHomology.GridValues.CellSection
import Canon.Bridge.Proofs.InfinityCat.Rectification.SliceValues

/-!
# Values of slice sections at the whole grid

A section of the grids of the rectified quasicategory that is the relative nerve of slice sections
along the cells has, at the whole grid, the value of the slice sections there, once the cells of the
grid are renamed as the one point of `⟨1⟩`.

## Main results

* `InfinityCat.FinPtd.exists_eq_eqToHom`
* `InfinityCat.Rectification.evalId_map_section`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite
open Canon (SegalGamma NerveSection MultiSimplex)
open HigherCat.Bridge (overChainIso)

namespace InfinityCat

/-- An isomorphism of finite pointed sets onto `⟨1⟩` is a transport. -/
theorem FinPtd.exists_eq_eqToHom {a : FinPtd.{u}} (f : a ⟶ FinPtd.of 1) [IsIso f] :
    ∃ h, f = eqToHom h := by
  obtain ⟨k⟩ := a
  let g : FinPtd.of 1 ⟶ FinPtd.of k := inv f
  have h₁ : ∀ i : Fin k, (f i).bind g = some i := fun i =>
    congrFun (IsIso.hom_inv_id f : f ≫ g = 𝟙 _) i
  have h₂ : (g 0).bind f = some 0 := congrFun (IsIso.inv_hom_id f : g ≫ f = 𝟙 _) 0
  have hf : ∀ i : Fin k, f i = some 0 := fun i => by
    obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 (h₁ i)
    rw [hj, Subsingleton.elim j 0]
  obtain ⟨i₀, -, -⟩ := Option.bind_eq_some_iff.1 h₂
  have : Subsingleton (Fin k) := ⟨fun i j => Option.some.inj <| by
    rw [← h₁ i, ← h₁ j, hf, hf]⟩
  have hk : k = 1 := by
    have h := Fintype.card_le_one_iff_subsingleton.2 this
    rw [Fintype.card_fin] at h
    have h₀ : (i₀ : ℕ) < k := i₀.2
    change k ≤ 1 at h
    omega
  subst hk
  exact ⟨rfl, funext fun i => (hf i).trans (congrArg some (Subsingleton.elim 0 i))⟩

namespace Rectification

noncomputable section

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A vertex with a slice section, moved to `⟨1⟩` by an isomorphism, evaluates to its value. -/
theorem evalId_map_fibre_of_isIso (s : SectionSimplex q 0)
    (f : s.base.obj (Fin.last 0) ⟶ FinPtd.of.{u} 1) [IsIso f] :
    (evalId q (FinPtd.of.{u} 1)).app (op ⦋0⦌)
      (((straighten q).map f).app (op ⦋0⦌) (s.fibre (Fin.last 0))) = s.value := by
  obtain ⟨h, rfl⟩ := FinPtd.exists_eq_eqToHom f
  exact evalId_map_fibre s (j := FinPtd.of.{u} 1) (ComposableArrows.ext₀ h)

/-- The value of slice sections along a functor, read off the slice section of the image chain. -/
theorem value_alongSect {A : Type u} [Category.{0} A] {G : A ⥤ FinPtd.{u}}
    (z : (sectionsAlong q G : SSet.{u}) _⦋0⦌) :
    SectionSimplex.value
      { base := z.1.1 ⋙ G
        sect := alongSect z
        isSection := isSliceSection_alongSect z } = (alongToTotal q G).app _ z := by
  refine congrArg (z.1.2.sect.app (op ⦋0⦌)) (Subtype.ext (Prod.ext rfl ?_))
  exact congrArg ((nerveMap (idArrow FinPtd.{u})).app (op ⦋0⦌)) z.2

variable (hq : IsSymmetricMonoidal q) {n : ℕ}

/-- The vertex of the relative nerve of the grids given by a slice section along the cells. -/
def gridVertex (z : (sectionsAlong q ((gammaIndex.{u} n).obj (1 : ℕ)) : SSet.{u}) _⦋0⦌) :
    Canon.RelativeNerve.Simplex (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)) 0 :=
  (Canon.RelativeNerve.mapNat ((gammaDiagramsIso hq n).inv.app (1 : ℕ))).app (op ⦋0⦌)
    (((gammaToRelative q n).app (1 : ℕ)).app (op ⦋0⦌) z)

/-- The last value of the vertex given by a slice section, moved to `⟨1⟩` by an isomorphism,
evaluates to the value of the slice section. -/
theorem evalId_map_lastValue
    (z : (sectionsAlong q ((gammaIndex.{u} n).obj (1 : ℕ)) : SSet.{u}) _⦋0⦌)
    {a : (MultiSimplex n)ᵒᵖ} (ha : (gridVertex hq z).base.obj (Fin.last 0) = a)
    (g : SegalGamma.smash.obj (SegalGamma.mk 1, (SegalGamma.ofSimplices n).obj a) ⟶
      SegalGamma.mk 1) [IsIso g] :
    (evalId q (FinPtd.of.{u} 1)).app (op ⦋0⦌)
      (((symmetricMonoidal hq).diagram.map g).app (op ⦋0⦌)
        (Canon.RelativeNerve.lastValue (gridVertex hq z) ha)) =
      (alongToTotal q ((gammaIndex n).obj (1 : ℕ))).app (op ⦋0⦌) z := by
  subst ha
  let s₀ : SectionSimplex q 0 :=
    { base := z.1.1 ⋙ (gammaIndex.{u} n).obj (1 : ℕ)
      sect := alongSect z
      isSection := isSliceSection_alongSect z }
  let f₁ := (gridIndexIso.{u} n).inv.app ((1 : ℕ), (gridVertex hq z).base.obj (Fin.last 0))
  let f : s₀.base.obj (Fin.last 0) ⟶ FinPtd.of.{u} 1 := f₁ ≫ FinPtd.ofSegal.{u}.map g
  have hf : IsIso f := IsIso.comp_isIso' (inferInstanceAs (IsIso ((gridIndexIso.{u} n).inv.app _)))
    (inferInstanceAs (IsIso (FinPtd.ofSegal.{u}.map g)))
  refine Eq.trans ?_ ((evalId_map_fibre_of_isIso s₀ f).trans (value_alongSect z))
  refine congrArg ((evalId q (FinPtd.of.{u} 1)).app (op ⦋0⦌)) ?_
  have e₁ : Canon.RelativeNerve.lastValue (gridVertex hq z) rfl =
      (gridVertex hq z).fibre (Fin.last 0) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)).map_id _) (op ⦋0⦌)) _ :)
  refine (congrArg (((symmetricMonoidal hq).diagram.map g).app (op ⦋0⦌)) e₁).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((straighten q).map_comp f₁ (FinPtd.ofSegal.{u}.map g)) (op ⦋0⦌))
      (s₀.fibre (Fin.last 0))).symm

variable {I : Fin n → SimplexCategory}

/-- A section of the grids given by slice sections along the cells has the value of the slice
sections at the whole grid. -/
theorem evalId_map_section
    (s : NerveSection (nerveMap (Over.forget (I : MultiSimplex n)).op)
      (((symmetricMonoidal hq).gridDiagram n).obj (SegalGamma.mk 1)))
    (L : NDelta.over.{u} I ⟶ (gammaSections q n).obj (1 : ℕ))
    (h : L ≫ (gammaToRelative q n).app (1 : ℕ) ≫
        Canon.RelativeNerve.mapNat ((gammaDiagramsIso hq n).inv.app (1 : ℕ)) =
      (overChainIso I).hom ≫ (Canon.RelativeNerve.sectionEquiv s).1)
    (g : SegalGamma.smash.obj (SegalGamma.mk 1, (SegalGamma.ofSimplices n).obj (op I)) ⟶
      SegalGamma.mk 1) [IsIso g] :
    (evalId q (FinPtd.of.{u} 1)).app (op ⦋0⦌)
        (((symmetricMonoidal hq).diagram.map g).app (op ⦋0⦌)
          (s.app (m := op ⦋0⦌) ((Functor.const _).obj (op (Over.mk (𝟙 (I : MultiSimplex n))))))) =
      (L ≫ alongToTotal q ((gammaIndex n).obj (1 : ℕ))).app (op ⦋0⦌)
        (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} I))))) := by
  let x : (NDelta.over.{u} I) _⦋0⦌ := nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} I))))
  let σ := ((overChainIso I).hom.app (op ⦋0⦌) x).down
  have hσ : (Functor.const _).obj (op (Over.mk (𝟙 (I : MultiSimplex n)))) = σ :=
    ComposableArrows.ext₀ rfl
  let z : (sectionsAlong q ((gammaIndex.{u} n).obj (1 : ℕ)) : SSet.{u}) _⦋0⦌ := L.app _ x
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) x
  have hb := Functor.congr_obj ((Canon.RelativeNerve.sectionEquiv s).2 (op ⦋0⦌) ⟨σ⟩) (Fin.last 0)
  have ht : (gridVertex hq z).base.obj (Fin.last 0) = op I :=
    (congrArg (fun r : Canon.RelativeNerve.Simplex _ 0 => r.base.obj (Fin.last 0)) e).trans hb
  refine Eq.trans ?_ (evalId_map_lastValue hq z ht g)
  refine congrArg (fun w => (evalId q (FinPtd.of.{u} 1)).app (op ⦋0⦌)
    (((symmetricMonoidal hq).diagram.map g).app (op ⦋0⦌) w)) ?_
  exact (eq_of_heq (NerveSection.app_heq s hσ)).trans ((app_eq_lastValue s σ).trans
    (Canon.RelativeNerve.lastValue_congr (t' := gridVertex hq z) e.symm hb ht))

end

end Rectification

end InfinityCat
