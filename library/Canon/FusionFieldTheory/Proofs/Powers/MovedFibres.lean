/-
Families with homotopies of their images under two maps joined by a path.
-/
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.ConstantSliceFibre
import Canon.FusionFieldTheory.Proofs.Powers.HoPullback
import Canon.Lemmas.HigherCat.MovedMappingFibres

/-!
# Two squares joined by paths

When two squares of maps are the ends of one square into path spaces, their maps on families with
homotopies of their images agree on components, once the second constant is reached along the path
of the first.

## Main results

* `FusionFieldTheory.constMapPoint_powerPath`: a constant family of paths.
* `FusionFieldTheory.powerPath_const`: families of constant paths.
* `FusionFieldTheory.move_mapπ₀_map`: **squares joined by paths.**
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial Opposite
  HigherCat
open CobordismLow.DimensionOne (swapLeft whiskerLeft_swapLeft)

noncomputable section

namespace FusionFieldTheory

variable {K : SSet.{0}}

/-- A constant family of paths is the path of constant maps. -/
theorem constMapPoint_powerPath {Z : SSet.{0}} {p : (pathSpace Z) _⦋0⦌}
    (δ : (Δ[1] : SSet.{0}) ⟶ Z) (hp : pathSpace.ofHom δ = SSet.const p) :
    constMapPoint K p ≫ powerPath K Z = pathSpace.ofHom (constPath K δ) := by
  rw [pathSpace.ofHom, constPath, ← curry_natural_left, powerPath, ← curry_natural_left,
    ← curry_natural_left]
  refine congrArg (fun t ↦ curry (curry t)) ?_
  have e : K ◁ constMapPoint K p ≫ (ihom.ev K).app (pathSpace Z) =
      snd K (Δ[0] : SSet.{0}) ≫ pathSpace.ofHom δ := by
    rw [← uncurry_eq, constMapPoint, uncurry_curry, hp, SSet.comp_const]
  have e' : (Δ[1] : SSet.{0}) ◁ pathSpace.ofHom δ ≫ (ihom.ev Δ[1]).app Z = fst _ _ ≫ δ := by
    rw [← uncurry_eq, pathSpace.ofHom, uncurry_curry]
  rw [reassoc_of% whiskerLeft_swapLeft, ← whiskerLeft_comp_assoc, e, whiskerLeft_comp_assoc, e',
    whiskerLeft_fst_assoc]
  simp [swapLeft]

/-- A family of constant paths is a constant path of families. -/
theorem powerPath_const (Z : SSet.{0}) :
    (ihom K).map (pathSpace.const Z) ≫ powerPath K Z = pathSpace.const ((ihom K).obj Z) := by
  rw [powerPath, ← curry_natural_left, ← curry_natural_left]
  conv_rhs => rw [pathSpace.const]
  refine congrArg curry ?_
  apply uncurry_injective
  rw [uncurry_curry, reassoc_of% whiskerLeft_swapLeft, ← whiskerLeft_comp_assoc,
    ihom.ev_naturality, whiskerLeft_comp_assoc, ← uncurry_eq (pathSpace.const Z), pathSpace.const,
    uncurry_curry, whiskerLeft_snd, uncurry_eq]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swapLeft]

variable {E E' Y Y' : SSet.{0}} [SSet.KanComplex Y] [SSet.KanComplex Y'] {F : E ⟶ E'} {f : Y ⟶ Y'}

/-- **Squares joined by paths.** -/
theorem move_mapπ₀_map (Q : E ⟶ pathSpace Y) (Q' : E' ⟶ pathSpace Y')
    (hQ : F ≫ Q' = Q ≫ (ihom Δ[1]).map f) {α₀ α₁ : E ⟶ Y} {β₀ β₁ : E' ⟶ Y'}
    (hα₀ : Q ≫ pathSpace.ev Y 0 = α₀) (hα₁ : Q ≫ pathSpace.ev Y 1 = α₁)
    (hβ₀ : Q' ≫ pathSpace.ev Y' 0 = β₀) (hβ₁ : Q' ≫ pathSpace.ev Y' 1 = β₁)
    (w₀ : F ≫ β₀ = α₀ ≫ f) (w₁ : F ≫ β₁ = α₁ ≫ f) {z : E' _⦋0⦌} {z₀ z₁ : Y' _⦋0⦌}
    (hz₀ : β₀.app (op ⦋0⦌) z = z₀) (hz₁ : β₁.app (op ⦋0⦌) z = z₁)
    (δ : (Δ[1] : SSet.{0}) ⟶ Y') (hδ : pathSpace.ofHom δ = SSet.const z ≫ Q')
    (h₀ : δ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) = z₀)
    (h₁ : δ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) = z₁)
    (u : SSet.π₀ (mappingFibre K F z)) :
    mappingFibre.move δ h₀ h₁ (SSet.mapπ₀ (mappingFibre.map α₀ β₀ w₀ hz₀) u) =
      SSet.mapπ₀ (mappingFibre.map α₁ β₁ w₁ hz₁) u := by
  have := kanComplex_pathSpace Y
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  let T := (ihom K).obj Y'
  let H' : (ihom K).obj (pathSpace Y) ⟶ pathSpace T :=
    (ihom K).map ((ihom Δ[1]).map f) ≫ powerPath K Y'
  have hev : ∀ i, H' ≫ pathSpace.ev T i = (ihom K).map (pathSpace.ev Y i ≫ f) := fun i ↦ by
    rw [Category.assoc, powerPath_ev, ← Functor.map_comp, pathSpace.map_ev]
  let m : mappingFibre K F z ⟶ hoPullback H' (pathSpace.ofHom (constPath K δ)) :=
    hoPullback.map ((ihom K).map Q) (𝟙 _) ((ihom K).map Q' ≫ powerPath K Y')
      (by simp only [H', ← Functor.map_comp_assoc, hQ])
      (by
        rw [Category.id_comp, constMapPoint, ← curry_natural_right_assoc, SSet.const_comp]
        exact constMapPoint_powerPath δ (hδ.trans (SSet.const_comp _ _)))
  -- the ends of paths of families, and their constant paths
  let c : (ihom K).obj Y ⟶ (ihom K).obj (pathSpace Y) := (ihom K).map (pathSpace.const Y)
  let e : ∀ i, (ihom K).obj (pathSpace Y) ⟶ (ihom K).obj Y := fun i ↦
    (ihom K).map (pathSpace.ev Y i)
  let g : Fin 2 → Y' _⦋0⦌ := ![z₀, z₁]
  have hg : ∀ i, pathSpace.ofHom (constPath K δ) ≫ pathSpace.ev T i = constMapPoint K (g i) :=
    Fin.forall_fin_two.2 ⟨ofHom_constPath_ev δ 0 h₀, ofHom_constPath_ev δ 1 h₁⟩
  let C : ∀ i, mappingFibre K f (g i) ⟶
      hoPullback ((ihom K).map (pathSpace.ev Y i ≫ f)) (constMapPoint K (g i)) := fun i ↦
    hoPullback.map c (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, ← Functor.map_comp, ← Category.assoc, pathSpace.const_ev,
        Category.id_comp]) (by rw [Category.comp_id, Category.id_comp])
  let P : ∀ i, hoPullback ((ihom K).map (pathSpace.ev Y i ≫ f)) (constMapPoint K (g i)) ⟶
      mappingFibre K f (g i) := fun i ↦
    hoPullback.map (e i) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, Functor.map_comp]) (by rw [Category.comp_id, Category.id_comp])
  have hCP : ∀ i, C i ≫ P i = 𝟙 _ := fun i ↦ hoPullback.hom_ext
    (by simp [C, P, c, e, ← Functor.map_comp, pathSpace.const_ev]) (by simp [C, P])
    (by simp [C, P])
  let N : ∀ i, hoPullback H' (pathSpace.ofHom (constPath K δ)) ⟶
      hoPullback ((ihom K).map (pathSpace.ev Y i ≫ f)) (constMapPoint K (g i)) := fun i ↦
    hoPullback.map (𝟙 _) (𝟙 _) (pathSpace.ev T i) ((hev i).trans (Category.id_comp _).symm)
      ((hg i).trans (Category.id_comp _).symm)
  -- the two squares are the ends
  let M : ∀ (i) (α : E ⟶ Y) (β : E' ⟶ Y'), F ≫ β = α ≫ f → β.app (op ⦋0⦌) z = g i →
      (mappingFibre K F z ⟶ mappingFibre K f (g i)) := fun _ α β w hz ↦ mappingFibre.map α β w hz
  have hM : ∀ (i) (α : E ⟶ Y) (β : E' ⟶ Y') (w : F ≫ β = α ≫ f) (hz : β.app (op ⦋0⦌) z = g i),
      Q ≫ pathSpace.ev Y i = α → Q' ≫ pathSpace.ev Y' i = β → m ≫ N i ≫ P i = M i α β w hz := by
    intro i α β w hz hα hβ
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [m, N, P, M, e, mappingFibre.map, ← Functor.map_comp, hα]
    · simp [m, N, P, M, mappingFibre.map]
    · simp [m, N, P, M, T, mappingFibre.map, ← Functor.map_comp, powerPath_ev, hβ]
  have hPi : Function.Injective (SSet.mapπ₀ (P 0)) :=
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      ((Bridge.isWeakEquivalence_iff _).1 (InfinityCat.KanExtensions.isWeakEquivalence_ihom_map K
        ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_pathSpace_ev Y 0))))
      (isWeakEquivalence_id _) (isWeakEquivalence_id _) _ _).bijective_mapπ₀.1
  let v := SSet.mapπ₀ (M 0 α₀ β₀ w₀ hz₀) u
  have hv : SSet.mapπ₀ (N 0) (SSet.mapπ₀ m u) = SSet.mapπ₀ (C 0) v := hPi (by
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply,
      ← SSet.mapπ₀_comp_apply, hCP, Category.comp_id,
      hM 0 α₀ β₀ w₀ hz₀ hα₀ hβ₀])
  have k : hoPullback.homotopyEquiv H' (constPath K δ) (hev 0) (hev 1) (hg 0) (hg 1)
        (SSet.mapπ₀ (C 0) v) = SSet.mapπ₀ (C 1) (mappingFibre.move δ h₀ h₁ v) :=
    hoPullback.homotopyEquiv_map ((ihom K).map f ≫ pathSpace.const T) (constPath K δ) _ _ _ _ H'
      (constPath K δ) (hev 0) (hev 1) (hg 0) (hg 1) c (𝟙 T)
      (by
        rw [CategoryTheory.Functor.map_id, Category.comp_id, ← Category.assoc, ← Functor.map_comp,
          pathSpace.const_map, Functor.map_comp, Category.assoc]
        exact congrArg ((ihom K).map f ≫ ·) (powerPath_const Y').symm)
      (Category.comp_id _) _ _ _ _ v
  have hN := hoPullback.homotopyEquiv_apply H' (constPath K δ) (hev 0) (hev 1) (hg 0) (hg 1)
    (SSet.mapπ₀ m u)
  change hoPullback.homotopyEquiv H' (constPath K δ) (hev 0) (hev 1) (hg 0) (hg 1)
    (SSet.mapπ₀ (N 0) (SSet.mapπ₀ m u)) = SSet.mapπ₀ (N 1) (SSet.mapπ₀ m u) at hN
  rw [hv, k] at hN
  have hP : ∀ i y, SSet.mapπ₀ (P i) (SSet.mapπ₀ (C i) y) = y := fun i y ↦ by
    rw [← SSet.mapπ₀_comp_apply, hCP, SSet.mapπ₀_id_apply]
  refine (hP 1 _).symm.trans ((congrArg (SSet.mapπ₀ (P 1)) hN).trans ?_)
  rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, hM 1 α₁ β₁ w₁ hz₁ hα₁ hβ₁]
  rfl

end FusionFieldTheory

end
