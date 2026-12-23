/-
The whiskering bijection of a paired module.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionCorner
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerRows
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedRetract
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PairedSteps
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StepProduct
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.UnitClassSummand
import Canon.TangleGeneral.Targets.Proofs.Truncation

/-!
# Whiskering by a paired module is bijective

Pair the module of a strict adjunction with the left adjoint of a second one, as a strict arrow,
and fold by a map that restricts to the identity on the first factor. If the unit of the second
adjunction has a split summand inclusion as a retract, then that retract gives cells with one more
index that are fixed away from the steps into the module, and at the action their endomorphism is
the image of the retract. So whiskering by the paired module is bijective on classes of cells.

## Main results

* `HigherFusion.hasWhiskerBijection_pairedModule`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open HigherFusion.AdjunctionCells
open HigherFusion.BarResolution
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

/-- A row of two segments is determined by its faces into the last object. -/
theorem eq_of_faces {R W : rightModuleCells₂.obj (op (biIndex 2 0))}
    (h₀ : rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op R =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W)
    (h₁ : rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op R =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W) :
    R = W := by
  have o₀ : R.1.obj (0 : Fin 3) = W.1.obj (0 : Fin 3) :=
    congrArg (fun v : rightModuleCells₂.obj (op (biIndex 1 0)) => (gridOf v).obj 0) h₁
  have o₁ : R.1.obj (1 : Fin 3) = W.1.obj (1 : Fin 3) :=
    congrArg (fun v : rightModuleCells₂.obj (op (biIndex 1 0)) => (gridOf v).obj 0) h₀
  have o₂ : R.1.obj (2 : Fin 3) = W.1.obj (2 : Fin 3) :=
    congrArg (fun v : rightModuleCells₂.obj (op (biIndex 1 0)) => (gridOf v).obj 1) h₀
  have l₁₂ : R.1.len 0 (1 : Fin 3) (2 : Fin 3) (by decide) =
      W.1.len 0 (1 : Fin 3) (2 : Fin 3) (by decide) :=
    congrArg (fun v : rightModuleCells₂.obj (op (biIndex 1 0)) => (gridOf v).len 0 0 1 (by decide))
      h₀
  have l₀₂ : R.1.len 0 (0 : Fin 3) (2 : Fin 3) (by decide) =
      W.1.len 0 (0 : Fin 3) (2 : Fin 3) (by decide) :=
    congrArg (fun v : rightModuleCells₂.obj (op (biIndex 1 0)) => (gridOf v).len 0 0 1 (by decide))
      h₁
  refine eq_of_row (funext fun i => ?_) fun i => ?_
  · fin_cases i
    exacts [o₀, o₁, o₂]
  · have eR := R.1.len_add 0 (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) (by decide) (by decide)
    have eW := W.1.len_add 0 (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) (by decide) (by decide)
    fin_cases i
    · change R.1.len 0 (0 : Fin 3) (1 : Fin 3) _ = W.1.len 0 (0 : Fin 3) (1 : Fin 3) _
      omega
    · exact l₁₂

variable {X : NUpleSimplicialSpace.{0} 3}

/-- Equal images of witnesses, with the map of the second named as a composite. -/
theorem objMap_compSpaceMap_comp_eq {S Y : NUpleSimplicialSpace.{0} 3} {a : S ⟶ Y} {F : Y ⟶ X}
    {f : S ⟶ X} (e : a ≫ F = f) {o₁ o₂ o₃ : S.Obj}
    {q : (Y.compSpace (objMap a o₁) (objMap a o₂) (objMap a o₃)).Obj}
    {t : (S.compSpace o₁ o₂ o₃).Obj}
    (h : HEq (objMap (compSpaceMap F (objMap a o₁) (objMap a o₂) (objMap a o₃)) q)
      (objMap (compSpaceMap f o₁ o₂ o₃) t)) :
    objMap (compSpaceMap F (objMap a o₁) (objMap a o₂) (objMap a o₃)) q =
      objMap (compSpaceMap (a ≫ F) o₁ o₂ o₃) t := by
  subst e
  exact eq_of_heq h

/-- The rows at the action are the sides of the row at a witness. -/
theorem isRow_action_of_witness {μ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    {x z : X.Obj} {W : rightModuleCells₂.obj (op (biIndex 2 0))}
    {w : rightModuleCells₂.obj (op (biIndex 1 1))} {q : (X.compSpace x x z).Obj}
    {g d : (X.homSpace x z).Obj} (hq : IsRow μ (compsSpan x x z) W q)
    (hg : objMap (X.compSecond x x z) q = g) (hd : objMap (X.compComposite x x z) q = d)
    (e₀ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)
    (e₁ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W) :
    IsRow μ (arrowsSpan x z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) d ∧
      IsRow μ (arrowsSpan x z) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) g := by
  subst hg hd
  rw [e₀, e₁]
  exact ⟨hq.comap (compCompositeMap _ _ _) hq.1.faces.2.2,
    hq.comap (compSecondMap _ _ _) hq.1.faces.2.1⟩

/-- The rows of a pair project to rows of its two factors. -/
theorem rows_of_pair {μ ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    {x z : (X ⊗ X).Obj} {w : rightModuleCells₂.obj (op (biIndex 1 1))}
    (hw : IsOver (CornerCells.pairCells μ ν) ![x, z] w)
    {u : rightModuleCells₂.obj (op (biIndex 1 0))} {A : ((X ⊗ X).homSpace x z).Obj}
    (hA : IsRow (CornerCells.pairCells μ ν) (arrowsSpan x z) u A) :
    IsOver μ ![objMap (fst X X) x, objMap (fst X X) z] w ∧
      IsOver ν ![objMap (snd X X) x, objMap (snd X X) z] w ∧
      IsRow μ (arrowsSpan (objMap (fst X X) x) (objMap (fst X X) z)) u
        (objMap (homSpaceMap (fst X X) x z) A) ∧
      IsRow ν (arrowsSpan (objMap (snd X X) x) (objMap (snd X X) z)) u
        (objMap (homSpaceMap (snd X X) x z) A) :=
  ⟨hw.comp_map (fst X X) fun v => by fin_cases v <;> rfl,
    hw.comp_map (snd X X) fun v => by fin_cases v <;> rfl,
    hA.comp_map_arrow (fst X X), hA.comp_map_arrow (snd X X)⟩

/-- **Bijectivity from a corner at a witness.** For cells over given objects it is enough to have
the corner at the row of a witness of a letter and the module. -/
theorem hasWhiskerBijection_of_witnessCorner (hX : IsCompleteNFoldSegal X) (hn : IsNCategory X)
    {μ ν' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = ν'.app k) {o : Fin 3 → X.Obj}
    (hμ : ∀ v : rightModuleCells₂.obj (op (biIndex 0 0)),
      IsOver μ (fun _ => o ((gridOf v).obj 0)) v)
    {a b : X.Obj} (ha : o 1 = a) (hb : o 2 = b)
    {W : rightModuleCells₂.obj (op (biIndex 2 0))} {w₀ : rightModuleCells₂.obj (op (biIndex 1 1))}
    (hs : HasShape w₀ 2 1 0)
    (e₀ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₀ =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)
    (e₁ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₀ =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W)
    {t₀ : (X.homSpace a a).Obj} {U₀ p₀ : (X.homSpace a b).Obj}
    (τ₀ : SpanPoint (X.compFirst a a b) (X.compSecond a a b) (X.compComposite a a b) t₀ U₀ p₀)
    (hq : IsRow μ (compsSpan a a b) W τ₀.pt) (E : CornerCells μ)
    (hfix : ∀ w : rightModuleCells₂.obj (op (biIndex 1 1)),
      (gridOf w).obj 0 = (gridOf w).obj 1 → E.IsFixed w (𝟙 _))
    (H : ∀ (hw : IsOver μ ![a, b] w₀)
      (hp : IsRow μ (arrowsSpan a b) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₀) p₀)
      (hU : IsRow μ (arrowsSpan a b) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₀) U₀),
      ∃ (t₁ : (X.homSpace a a).Obj) (p₁ : (X.homSpace a b).Obj)
        (τ₁ : SpanPoint (X.compFirst a a b) (X.compSecond a a b) (X.compComposite a a b) t₁ U₀ p₁)
        (e : hoCat ((X.homSpace a b).homSpace p₁ U₀))
        (y y₀ : hoCat ((X.homSpace a a).homSpace t₀ t₁)) (i : y₀ ⟶ y) (r : y ⟶ y₀),
        i ≫ r = 𝟙 y₀ ∧
        (∀ (s : (X.homSpace a a).Obj) (q : (X.homSpace a b).Obj)
          (σ : SpanPoint (X.compFirst a a b) (X.compSecond a a b) (X.compComposite a a b) s U₀ q),
          (moduleAction (n := 0) hX (isCompleteNFoldSegal_homSpace hX a b) σ τ₁ e).Full ∧
            (moduleAction (n := 0) hX (isCompleteNFoldSegal_homSpace hX a b) σ τ₁ e).Faithful) ∧
        (∀ s, (compRight (n := 0) (isCompleteNFoldSegal_homSpace hX a a) s y₀).Full ∧
            (compRight (n := 0) (isCompleteNFoldSegal_homSpace hX a a) s y₀).Faithful) ∧
        ∃ k : (moduleAction (n := 0) hX (isCompleteNFoldSegal_homSpace hX a b) τ₀ τ₁ e).obj y ≅
            stepSelf hw hp hU h,
          (moduleAction (n := 0) hX (isCompleteNFoldSegal_homSpace hX a b) τ₀ τ₁ e).map (r ≫ i) ≫
              k.hom = k.hom ≫ stepEndo hw hp hU h E) :
    HasWhiskerBijection (cellClassesπ μ ν' h) := by
  subst ha hb
  have hKan : ∀ k, SSet.KanComplex (X.obj k) := fun k => hX.1.kanComplex_level k
  refine hasWhiskerBijection_of_actionCorner E hfix h hKan hX
    (fun a b => isCompleteNFoldSegal_homSpace hX a b)
    (isProductOverSteps_cellClassesπ _ ν' h (TangleGeneral.isNFoldSegal_truncation hX.1).1
      (isNUpleSegal_moduleCells₂ fun e => e rfl)
      (hasConstantColumns_moduleCells₂ ({0}ᶜ : Set (Fin 3)))
      (isWeakEquivalence_toComponents_cellPaths_step _ ν' h hn hKan fun u =>
        ⟨_, _, fun i => by fin_cases i <;> exact isOver_objects hμ u _⟩)) o hμ ?_
  intro w hsw hw t p U τ hp hU R hR R₀ R₁
  have ew : w = w₀ := eq_of_hasShape hsw hs (by simp)
  subst ew
  have eR : R = W := eq_of_faces (R₀.trans e₁) (R₁.trans e₀)
  subst eR
  have hpt : τ.pt = τ₀.pt := hR.unique hq
  have et : t = t₀ := τ.fst_eq.symm.trans ((congrArg _ hpt).trans τ₀.fst_eq)
  subst et
  have eU : U = U₀ := τ.snd_eq.symm.trans ((congrArg _ hpt).trans τ₀.snd_eq)
  subst eU
  have ep : p = p₀ := τ.third_eq.symm.trans ((congrArg _ hpt).trans τ₀.third_eq)
  subst ep
  have eτ : τ = τ₀ := by
    cases τ
    cases τ₀
    cases hpt
    rfl
  subst eτ
  exact H hw hp hU

section Image

variable (G : X ⊗ X ⟶ X) {x z : (X ⊗ X).Obj}

/-- At a step the endomorphism of the image of a product, where the first cells are fixed, is the
fold of the identity and the endomorphism of the second cells, by any functor that folds pairs. -/
theorem exists_stepEndo_prod_map
    {μ ν ζ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X} (E : CornerCells μ)
    (E' : CornerCells ν) (hζ : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ →
      (CornerCells.pairCells μ ν ≫ (truncation 2 1).map G).app k = ζ.app k)
    {w : rightModuleCells₂.obj (op (biIndex 1 1))} {A T : ((X ⊗ X).homSpace x z).Obj}
    (hw : IsOver (CornerCells.pairCells μ ν) ![x, z] w)
    (hA : IsRow (CornerCells.pairCells μ ν) (arrowsSpan x z) (rightModuleCells₂.map
      (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
    (hT : IsRow (CornerCells.pairCells μ ν) (arrowsSpan x z) (rightModuleCells₂.map
      (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)
    (hw₁ : IsOver μ ![objMap (fst X X) x, objMap (fst X X) z] w)
    (hA₁ : IsRow μ (arrowsSpan (objMap (fst X X) x) (objMap (fst X X) z))
      (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) (objMap (homSpaceMap (fst X X) x z) A))
    (hT₁ : IsRow μ (arrowsSpan (objMap (fst X X) x) (objMap (fst X X) z))
      (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) (objMap (homSpaceMap (fst X X) x z) T))
    (hw₂ : IsOver ν ![objMap (snd X X) x, objMap (snd X X) z] w)
    (hA₂ : IsRow ν (arrowsSpan (objMap (snd X X) x) (objMap (snd X X) z))
      (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) (objMap (homSpaceMap (snd X X) x z) A))
    (hT₂ : IsRow ν (arrowsSpan (objMap (snd X X) x) (objMap (snd X X) z))
      (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) (objMap (homSpaceMap (snd X X) x z) T))
    (hw' : IsOver (CornerCells.pairCells μ ν ≫ (truncation 2 1).map G)
      ![objMap G x, objMap G z] w)
    (hA' : IsRow (CornerCells.pairCells μ ν ≫ (truncation 2 1).map G)
      (arrowsSpan (objMap G x) (objMap G z)) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
        (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) (objMap (homSpaceMap G x z) A))
    (hT' : IsRow (CornerCells.pairCells μ ν ≫ (truncation 2 1).map G)
      (arrowsSpan (objMap G x) (objMap G z)) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
        (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) (objMap (homSpaceMap G x z) T))
    (hE : E.IsFixed w (𝟙 _))
    (Φ : hoCat ((X.homSpace (objMap (fst X X) x) (objMap (fst X X) z)).homSpace
        (objMap (homSpaceMap (fst X X) x z) A) (objMap (homSpaceMap (fst X X) x z) T)) ×
      hoCat ((X.homSpace (objMap (snd X X) x) (objMap (snd X X) z)).homSpace
        (objMap (homSpaceMap (snd X X) x z) A) (objMap (homSpaceMap (snd X X) x z) T)) ⥤
      hoCat ((X.homSpace (objMap G x) (objMap G z)).homSpace
        (objMap (homSpaceMap G x z) A) (objMap (homSpaceMap G x z) T)))
    (ι : (hoCat.map (homSpaceMap (homSpaceMap (fst X X) x z) A T)).prod'
        (hoCat.map (homSpaceMap (homSpaceMap (snd X X) x z) A T)) ⋙ Φ ≅
      hoCat.map (homSpaceMap (homSpaceMap G x z) A T))
    {φ : stepSelf (μ' := ν) hw₂ hA₂ hT₂ (fun _ _ => rfl) ⟶
      stepSelf (μ' := ν) hw₂ hA₂ hT₂ (fun _ _ => rfl)}
    (hφ : stepEndo (μ' := ν) hw₂ hA₂ hT₂ (fun _ _ => rfl) E' = φ) :
    ∃ k : Φ.obj (stepSelf (μ' := μ) hw₁ hA₁ hT₁ (fun _ _ => rfl),
          stepSelf (μ' := ν) hw₂ hA₂ hT₂ (fun _ _ => rfl)) ≅ stepSelf hw' hA' hT' hζ,
      Φ.map (Prod.mkHom (𝟙 _) φ) ≫ k.hom =
        k.hom ≫ stepEndo hw' hA' hT' hζ ((E.prod E').map G) := by
  subst hφ
  exact CornerCells.exists_endo_prod_map E E' G (μ₁ := μ) (ν₁ := ν) (fun _ _ => rfl)
    (fun _ _ => rfl) hζ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl w hw hw₁ hw₂ hw' hA hT hA₁
    hT₁ hA₂ hT₂ hA' hT' hE Φ ι

end Image

set_option maxHeartbeats 1600000 in
-- The values on charts and on spaces of arrows agree only after unfolding the charts.
/-- **Bijectivity from the retract of a unit.** For a pair of adjunctions as one map `a`, cells
that pair the module of the first with the left adjoint of the second have a whiskering bijection
after folding, if the unit of the second has a split summand inclusion as a retract. -/
theorem hasWhiskerBijection_pairedCorner (fX : Canon.IsInjectivelyFibrant X)
    (hX : IsCompleteNFoldSegal X) (hn : IsNCategory X) (G : X ⊗ X ⟶ X)
    (a : adjunctionShape ⟶ X ⊗ X)
    {μL κ ν' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    (hμL : μL = (truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ a ≫ fst X X))
    {M : (Canon.MultiSimplicialSpace.Hom (objMap (snd X X) (objMap a one))
      (objMap (snd X X) (objMap a two))).Object}
    (hκ : ∀ {b c : ℕ} (w : rightModuleCells₂.obj (op (biIndex b c))), cubeValue κ w =
      (X.map (cubeHom (moduleCut₂ w) (SimplexCategory.const ⦋c⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌)
        (arrowCell M))
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ →
      (CornerCells.pairCells μL κ ≫ (truncation 2 1).map G).app k = ν'.app k)
    (hO : ∀ v, IsOver (CornerCells.pairCells μL κ)
      (fun _ => objectsOf (objMap a one) (objMap a two) v) v)
    {W : rightModuleCells₂.obj (op (biIndex 2 0))} {w₀ : rightModuleCells₂.obj (op (biIndex 1 1))}
    (hs : HasShape w₀ 2 1 0)
    (e₀ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₀ =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)
    (e₁ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₀ =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W)
    {wt tu : (adjunctionShape.compSpace one one two).Obj}
    (hwt : witnessCell (K := op (zeroIndex 2)) wt = triCell 0 2 3 (by decide) (by decide))
    (oa : objMap (adjunctionShape.compFirst one one two) tu = adjunctionShape.idHom one)
    (ob : objMap (adjunctionShape.compSecond one one two) tu = left)
    (od : objMap (adjunctionShape.compComposite one one two) tu = left)
    (ha : objMap (adjunctionShape.compFirst one one two) wt = letter)
    (hb : objMap (adjunctionShape.compSecond one one two) wt = left)
    (hd : objMap (adjunctionShape.compComposite one one two) wt = leftWord)
    {u₁ : ((adjunctionShape.compSpace one one two).homSpace tu wt).Obj}
    (ua : objMap (homSpaceMapOfEq (adjunctionShape.compFirst one one two) oa ha) u₁ = unit)
    (ub : objMap (homSpaceMapOfEq (adjunctionShape.compSecond one one two) ob hb) u₁ =
      (adjunctionShape.homSpace one two).idHom left)
    (ud : objMap (homSpaceMapOfEq (adjunctionShape.compComposite one one two) od hd) u₁ = leftUnit)
    {u : X.Obj} (hG : lift (𝟙 X) (toPointShape X ≫ pointMap X u) ≫ G = 𝟙 X) {x : X.Obj}
    (hP : objMap (lift (𝟙 X) (toPointShape X ≫ pointMap X u)) x = objMap a one)
    {t : (X.homSpace x x).Obj} {f : ((X ⊗ X).homSpace (objMap a one) (objMap a one)).Obj}
    (hf : objMap (homSpaceMapOfEq (lift (𝟙 X) (toPointShape X ≫ pointMap X u)) hP hP) t = f)
    {d₂ : ((X ⊗ X).homSpace (objMap a one) (objMap a two)).Obj}
    (τ₀ : (arrowSpan (n := 0) (hX.tensor hX) (objMap a one) (objMap a one) (objMap a two)).Point f
      (objMap (homSpaceMap a one two) left) d₂)
    (hq : IsRow (CornerCells.pairCells μL κ) (compsSpan _ _ _) W τ₀.pt)
    (hq₁ : objMap (compSpaceMap (fst X X) _ _ _) τ₀.pt =
      objMap (compSpaceMap (a ≫ fst X X) one one two) wt)
    (hq₂ : objMap (compSpaceMap (snd X X) _ _ _) τ₀.pt =
      objMap (compSpaceMap (a ≫ snd X X) one one two) tu)
    (hy : ∃ y₀, IsSplitInclusion (n := 0) (isCompleteNFoldSegal_homSpace hX
        (objMap (a ≫ snd X X) one) (objMap (a ≫ snd X X) one)) y₀ ∧
      ∃ (i : y₀ ⟶ unitClass (a ≫ snd X X) (objMap_homSpaceMap_idHom (a ≫ snd X X) one))
        (r : unitClass (a ≫ snd X X) (objMap_homSpaceMap_idHom (a ≫ snd X X) one) ⟶ y₀),
        i ≫ r = 𝟙 y₀) :
    HasWhiskerBijection (cellClassesπ (CornerCells.pairCells μL κ ≫ (truncation 2 1).map G) ν'
      h) := by
  -- the data below are taken for an abstract goal, whose re-checking is cheap
  suffices key : ∀ P : Prop, (_ → P) → P from key _ id
  intro P conclude
  have hw : IsOver (CornerCells.pairCells μL κ) ![objMap a one, objMap a two] w₀ :=
    isOver_of_objectsOf hO w₀ fun i => by
      fin_cases i
      exacts [(if_neg (hs.1.trans_ne (by decide))).symm, (if_pos hs.2.1).symm]
  have hrows := isRow_action_of_witness hq τ₀.snd_eq τ₀.third_eq e₀ e₁
  obtain ⟨hw₁, hw₂, hA₁, hA₂⟩ := rows_of_pair hw hrows.1
  obtain ⟨-, -, hT₁, hT₂⟩ := rows_of_pair hw hrows.2
  let s₁ := stepSelf (μ := μL) (μ' := μL) hw₁ hA₁ hT₁ (fun _ _ => rfl)
  let s₂ := stepSelf (μ := κ) (μ' := κ) hw₂ hA₂ hT₂ (fun _ _ => rfl)
  have hadj := exists_adjunction_read hX (a ≫ G) ha hb hd hwt
  obtain ⟨adj, ψ, hψ⟩ := hadj
  -- the data at the walking adjunction are checked without unfolding its cells
  with_reducible
    have corner := exists_pairedCorner (n := 0) hX G a ha hb hd oa ob od ua ub ud
      leftUnit_comp_action adj ψ hψ (u := u)
  -- the dimensions are written as numerals
  dsimp +instances only [Nat.reduceAdd] at corner
  have corner₂ := corner hG hP hf τ₀ hq₁ hq₂
    (z := X.idHom (objMap (a ≫ snd X X) one))
    (objMap_homSpaceMap_idHom (a ≫ snd X X) one)
  with_reducible
    have corner₃ := @corner₂ hy
  have k₁ : ∀ eA eT, hoCat.homMk s₁.as = hoCat.homMk (objMap
      (homSpaceMapOfEq (homSpaceMap (a ≫ fst X X) one two) eA eT) action) :=
    fun eA eT => homMk_pairSelf_action (a ≫ fst X X) hμL hs hw₁ hA₁ hT₁ eA eT
  have k₂ : ∀ e, hoCat.homMk s₂.as = eqToHom (congrArg hoCat.mk e) :=
    fun e => homMk_pairSelf_arrow hκ hw₂ hA₂ hT₂ hs e
  have corner₄ := @corner₃ s₁ k₁ s₂ k₂
  obtain ⟨φ, hφ⟩ := corner₄
  clear k₁ k₂ corner₂ corner₃ corner
  have hcell := exists_ofCell_endo hκ hw₂ hA₂ hT₂ fX
    (fun A => (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_homSpace hX _ _)
      A A).1.isSegalSpace_zeroSlice) hs φ
  obtain ⟨ε, hc, hb', ha', hε⟩ := hcell
  let o : Fin 3 → X.Obj := fun i =>
    if i = 2 then objMap G (objMap a two) else objMap G (objMap a one)
  have hμ : ∀ v : rightModuleCells₂.obj (op (biIndex 0 0)),
      IsOver (CornerCells.pairCells μL κ ≫ (truncation 2 1).map G)
        (fun _ => o ((gridOf v).obj 0)) v :=
    fun v => (hO v).comp_map G fun _ => by
      by_cases h' : (gridOf v).obj 0 = 2 <;>
        simp only [o, objectsOf, h', if_true, if_false]
  have ι := spanCompIso ((((isPairSpan_projections (n := 0) hX).homSpace (objMap a one)
    (objMap a two))).homSpace d₂ (objMap (homSpaceMap a one two) left))
    (homSpaceMap (homSpaceMap G (objMap a one) (objMap a two)) d₂
      (objMap (homSpaceMap a one two) left))
  dsimp +instances only [Nat.reduceAdd] at ι
  dsimp +instances only [pairedArrows, Nat.reduceAdd] at hφ
  refine conclude (hasWhiskerBijection_of_witnessCorner hX hn h hμ (if_neg (by decide))
    (if_pos rfl) hs e₀ e₁ (pointImage (hX.tensor hX) hX G τ₀) (hq.comp_map_witness G)
    (((CornerCells.constant μL).prod (CornerCells.ofCell κ (arrowCell M) hκ ε hc hb' ha')).map G)
    (fun w hw' => ((CornerCells.isFixed_constant μL w _).prod
      (CornerCells.isFixed_ofCell w _ hw')).map G) fun hw' hp₀ hU => ?_)
  dsimp +instances only [Nat.reduceAdd] at hp₀ hU hrows hw₁ hA₁ hT₁ hw₂ hA₂ hT₂ hε ⊢
  obtain ⟨k, hk⟩ := exists_stepEndo_prod_map G (CornerCells.constant μL)
    (CornerCells.ofCell κ (arrowCell M) hκ ε hc hb' ha') h hw hrows.1 hrows.2 hw₁ hA₁ hT₁ hw₂ hA₂
    hT₂ hw' hp₀ hU (CornerCells.isFixed_constant μL w₀ _) _ ι hε
  have hcorner := @hφ (stepSelf hw' hp₀ hU h) _ k hk
  dsimp +instances only [Nat.reduceAdd] at hcorner ⊢
  exact hcorner

set_option maxHeartbeats 1600000 in
-- The values on charts and on spaces of arrows agree only after unfolding the charts.
/-- **Whiskering by a paired module is bijective.** The module of an adjunction paired with the
left adjoint of a second one whose unit has a split summand inclusion as a retract, folded by a
map that is the identity on the first factor, has a whiskering bijection against every map of
cells with the same rows. -/
theorem hasWhiskerBijection_pairedModule (fX : Canon.IsInjectivelyFibrant X)
    (hX : IsCompleteNFoldSegal X) (hn : IsNCategory X) (G : X ⊗ X ⟶ X)
    (aL av : adjunctionShape ⟶ X)
    (hG : lift (𝟙 X) (toPointShape X ≫ pointMap X (objMap av one)) ≫ G = 𝟙 X)
    (hy : ∃ y₀, IsSplitInclusion (n := 0)
        (isCompleteNFoldSegal_homSpace hX (objMap av one) (objMap av one)) y₀ ∧
      ∃ (i : y₀ ⟶ unitClass av (objMap_homSpaceMap_idHom av one))
        (r : unitClass av (objMap_homSpaceMap_idHom av one) ⟶ y₀), i ≫ r = 𝟙 y₀)
    (ν' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ →
      ((truncation 2 1).map (lift (rightModuleIncl ≫ moduleToAdjunction ≫ aL)
        (collapseModule ((av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
          FreeAdjunctionCell.leftAdjoint)) ≫ G) :
        rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X).app k = ν'.app k) :
    HasWhiskerBijection (cellClassesπ ((truncation 2 1).map
      (lift (rightModuleIncl ≫ moduleToAdjunction ≫ aL)
        (collapseModule ((av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
          FreeAdjunctionCell.leftAdjoint)) ≫ G)) ν' h) := by
  let c := (av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
    FreeAdjunctionCell.leftAdjoint
  let μL : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X :=
    (truncation 2 1).map (rightModuleIncl ≫ moduleToAdjunction ≫ aL)
  let κ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X :=
    (truncation 2 1).map (collapseModule c)
  let μp := CornerCells.pairCells (S := rightModuleCells₂) μL κ
  change ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ →
    (μp ≫ (truncation 2 1).map G).app k = ν'.app k at h
  change HasWhiskerBijection (cellClassesπ (μp ≫ (truncation 2 1).map G) ν' h)
  -- the data below are taken for an abstract goal, whose re-checking is cheap
  suffices key : ∀ P : Prop, (_ → P) → P from key _ id
  intro P conclude
  obtain ⟨W, w₀, hW₀, hW₁, hW₂, hl₀, hl₁, hs, e₀, e₁⟩ := exists_actionCells
  obtain ⟨tu, wt, htu, hwt, oa, ob, od, ha, hb, hd, u₁, ua, ub, ud⟩ := exists_witnessArrow_leftUnit
  obtain ⟨hO, hP, q, hq, q₁, q₂, qb, qf⟩ :=
    exists_pairedWitness aL av ha hb hwt htu hW₀ hW₁ hW₂ hl₀ hl₁ μp rfl
  obtain ⟨-, -, M, -, hκ⟩ := exists_collapseRows av κ rfl hW₀ hW₁ hW₂ htu
  refine conclude (hasWhiskerBijection_pairedCorner fX hX hn G (lift aL av) (μL := μL) (κ := κ)
    rfl (M := M) hκ h hO hs e₀ e₁ hwt oa ob od ha hb hd ua ub ud hG hP (qf hP).symm
    ⟨q, rfl, qb, rfl⟩ hq (objMap_compSpaceMap_comp_eq (lift_fst aL av) (heq_of_eq q₁))
    (objMap_compSpaceMap_comp_eq (lift_snd aL av) (heq_of_eq q₂)) ?_)
  rwa [lift_snd]

end HigherFusion

end
