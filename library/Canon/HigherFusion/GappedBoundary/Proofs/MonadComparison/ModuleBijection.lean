import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ActionTransport
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellInduction
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerCongruence
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StepBijection

/-!
# Whiskering by the module is bijective on classes, up to a corner

For two strict right modules with equal rows, whiskering a class of the monad by the module and
composing it with a class at the action is bijective up to a natural corner, once "whisker by the
module, then compose with the action" is fully faithful after the corner.

## Main results

* `HigherFusion.hasWhiskerBijection_of_corner`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

open CellElements

/-- A face of an element is its restriction along the maps of indices. -/
theorem CellElements.face_eq_map {D : (MultiSimplex 2)ᵒᵖ ⥤ Type} {a b : ℕ}
    (y : D.obj (op (biIndex a b))) {i j : Fin (a + 1)} {hij : i ≤ j} {r s : Fin (b + 1)}
    {hrs : r ≤ s} {φ : ⦋1⦌ ⟶ ⦋a⦌} {ψ : ⦋1⦌ ⟶ ⦋b⦌} (hφ : SimplexCategory.mkOfLe i j hij = φ)
    (hψ : SimplexCategory.mkOfLe r s hrs = ψ) :
    face y i j hij r s hrs = D.map (biHom (K := biIndex a b) φ ψ).op y := by
  subst hφ hψ
  rfl

/-- A step to a word of one letter is determined by its shape. -/
theorem eq_of_hasShape {w w' : rightModuleCells₂.obj (op (biIndex 1 1))} {o : Fin 3} {n m : ℕ}
    (hw : HasShape w o n m) (hw' : HasShape w' o n m)
    (hm : m + (if o = 2 then 1 else 0) = 1) : w = w' := by
  have key : ∀ {v : rightModuleCells₂.obj (op (biIndex 1 1))}, HasShape v o n m →
      (gridOf v).fibreSizes 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) =
        [n + if o = 2 then 1 else 0] := fun {v} hv => by
    have s : Shaped (𝟙 rightModuleCells₂) v o n m := hv
    obtain ⟨k, hk⟩ := List.length_eq_one_iff.1
      ((MonadModulesCell.length_fibreSizes (gridOf v) (Fin.zero_le _) (Fin.zero_le _)).trans
        (s.len_one.trans hm))
    have hs := (gridOf v).sum_fibreSizes (i := 0) (j := 1) (Fin.zero_le _) (r := 0) (s := 1)
      (Fin.zero_le _)
    rw [hk, List.sum_singleton] at hs
    rw [hk, hs]
    exact congrArg (fun t => [t]) s.len_zero
  have s : Shaped (𝟙 rightModuleCells₂) w o n m := hw
  have s' : Shaped (𝟙 rightModuleCells₂) w' o n m := hw'
  refine Subtype.ext (MonadModulesCell.eq_of_fibreSizes (funext fun k => ?_) (fun r => ?_)
    ((key hw).trans (key hw').symm))
  · fin_cases k
    exacts [s.obj_zero.trans s'.obj_zero.symm, s.obj_one.trans s'.obj_one.symm]
  · fin_cases r
    exacts [s.len_zero.trans s'.len_zero.symm, s.len_one.trans s'.len_one.symm]

/-- A row is determined by its objects and its words. -/
theorem eq_of_row {a : ℕ} {v v' : rightModuleCells₂.obj (op (biIndex a 0))}
    (ho : (gridOf v).obj = (gridOf v').obj)
    (hl : ∀ i : Fin a, (gridOf v).len 0 i.castSucc i.succ (Fin.castSucc_le_succ i) =
      (gridOf v').len 0 i.castSucc i.succ (Fin.castSucc_le_succ i)) : v = v' :=
  Subtype.ext (grid_eq_of_successive ho
    (fun r i => by obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _; exact hl i)
    fun _ r => r.elim0)

/-- **The composites of elements over given cells.** Over a cell with two segments and one with
two steps, an element over the free step has the whiskering composite as the whole of elements
over these cells. -/
theorem exists_whiskerComp_elements {D : (MultiSimplex 2)ᵒᵖ ⥤ Type} {p : D ⟶ rightModuleCells₂}
    (hp : IsProductOverSteps p) {a c : D.obj (op (biIndex 1 1))} {n : ℕ}
    (hc : Shaped p c 1 n 1) (ha : Shaped p a 2 1 0)
    {W : rightModuleCells₂.obj (op (biIndex 2 1))} {V : rightModuleCells₂.obj (op (biIndex 1 2))}
    {w : rightModuleCells₂.obj (op (biIndex 1 1))}
    (W₀ : face W 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) = p.app _ c)
    (W₁ : face W 1 2 (by decide) 0 1 (Fin.zero_le _) = p.app _ (idModule hp 0))
    (V₀ : face V 0 1 (Fin.zero_le _) 0 1 (Fin.zero_le _) =
      face W 0 2 (Fin.zero_le _) 0 1 (Fin.zero_le _))
    (V₁ : face V 0 1 (Fin.zero_le _) 1 2 (by decide) = p.app _ a)
    (V₂ : face V 0 1 (Fin.zero_le _) 0 2 (Fin.zero_le _) = w) :
    ∃ cW cV d', IsWhiskerComp a c d' ∧ (∀ d'', IsWhiskerComp a c d'' → d'' = d') ∧
      p.app _ cW = W ∧ p.app _ cV = V ∧ p.app _ d' = w ∧
      D.map (biHom (K := biIndex 2 1) (SimplexCategory.δ 2) (𝟙 ⦋1⦌)).op cW = c ∧
      D.map (biHom (K := biIndex 2 1) (SimplexCategory.δ 0) (𝟙 ⦋1⦌)).op cW = idModule hp 0 ∧
      D.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 2)).op cV =
        D.map (biHom (K := biIndex 2 1) (SimplexCategory.δ 1) (𝟙 ⦋1⦌)).op cW ∧
      D.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 0)).op cV = a ∧
      D.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 1)).op cV = d' := by
  have nat : ∀ {K K'} (f : K ⟶ K') (y : D.obj K),
      rightModuleCells₂.map f (p.app _ y) = p.app _ (D.map f y) := fun f y =>
    (ConcreteCategory.congr_hom (p.naturality f) y).symm
  have δs : ∀ {i j : Fin 3} (hij : i ≤ j) (φ : ⦋1⦌ ⟶ ⦋2⦌), φ.toOrderHom 0 = i →
      φ.toOrderHom 1 = j → SimplexCategory.mkOfLe i j hij = φ := by
    intro i j hij φ h0 h1
    exact SimplexCategory.Hom.ext_one_left _ _ h0.symm h1.symm
  have one : SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le _) = 𝟙 ⦋1⦌ :=
    SimplexCategory.Hom.ext_one_left _ _
  obtain ⟨cW, cW₀, cW₁⟩ := exists_hcomp hp hc (shaped_idModule hp 0)
  have hcW : p.app _ cW = W := eq_of_stepAt_eq Nat.two_pos Nat.one_pos fun i r => by
    refine (nat _ cW).trans ?_
    fin_cases r; fin_cases i
    exacts [(congrArg _ cW₀).trans W₀.symm, (congrArg _ cW₁).trans W₁.symm]
  have top : hcomp c (idModule hp 0) = face cW 0 2 (Fin.zero_le _) 0 1 (Fin.zero_le _) := by
    rw [← hcomp_face hp cW 0 1 2 (Fin.zero_le _) (by decide) 0 1 (Fin.zero_le _), cW₀, cW₁]
  obtain ⟨cV, cV₀, cV₁⟩ := exists_vcomp hp (hc.hcomp hp (shaped_idModule hp 0)) ha
  have hcV : p.app _ cV = V := eq_of_stepAt_eq Nat.one_pos Nat.two_pos fun i r => by
    refine (nat _ cV).trans ?_
    fin_cases i; fin_cases r
    exacts [(congrArg _ cV₀).trans ((congrArg _ top).trans
      ((nat _ cW).symm.trans ((congrArg _ hcW).trans V₀.symm))),
      (congrArg _ cV₁).trans V₁.symm]
  have hd' : face cV 0 1 (Fin.zero_le _) 0 2 (Fin.zero_le _) =
      vcomp (hcomp c (idModule hp 0)) a := by
    rw [← cV₀, ← cV₁, vcomp_face hp]
  exact ⟨cW, cV, _, (isWhiskerComp_iff hp ha hc).2 hd',
    fun d'' hd'' => ((isWhiskerComp_iff hp ha hc).1 hd'').trans hd'.symm, hcW, hcV,
    (nat _ cV).symm.trans ((congrArg _ hcV).trans V₂),
    (face_eq_map cW (δs _ _ rfl rfl) one).symm.trans cW₀,
    (face_eq_map cW (δs _ _ rfl rfl) one).symm.trans cW₁,
    (face_eq_map cV one (δs _ _ rfl rfl)).symm.trans
      (cV₀.trans (top.trans (face_eq_map cW (δs _ _ rfl rfl) one))),
    (face_eq_map cV one (δs _ _ rfl rfl)).symm.trans cV₁,
    (face_eq_map cV one (δs _ _ rfl rfl)).symm⟩

section Rows

variable {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}

/-- A row of a restriction along segments is the restriction of the row. -/
theorem map_row_segments {a a' b : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (κ : ⦋0⦌ ⟶ ⦋b⦌)
    (W : S.obj (op (biIndex a b))) :
    S.map (biHom (K := biIndex a' b) (𝟙 ⦋a'⦌) κ).op
        (S.map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op W) =
      S.map (biHom (K := biIndex a 0) θ (𝟙 ⦋0⦌)).op
        (S.map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) κ).op W) := by
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  exact congrArg (fun t => S.map (Quiver.Hom.op t) W) (funext fun i => by fin_cases i <;> rfl)

/-- A row of a restriction along steps is a row. -/
theorem map_row_steps {a b b' : ℕ} (φ : ⦋b'⦌ ⟶ ⦋b⦌) (r : Fin (b' + 1))
    (V : S.obj (op (biIndex a b))) :
    S.map (biHom (K := biIndex a b') (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋b'⦌ r)).op
        (S.map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ).op V) =
      S.map (biHom (K := biIndex a b) (𝟙 ⦋a⦌)
        (SimplexCategory.const ⦋0⦌ ⦋b⦌ (φ.toOrderHom r))).op V := by
  rw [← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun t => S.map (Quiver.Hom.op t) V) (funext fun i => by fin_cases i <;> rfl)

variable {X : NUpleSimplicialSpace.{0} 3} {μ : S ⋙ discrete ⟶ (truncation 2 1).obj X}

/-- The row of a side of a cell with one step. -/
theorem IsRow.side {a a' : ℕ} {o : Fin (a + 1) → X.Obj} {o' : Fin (a' + 1) → X.Obj}
    {N : ObjectsSpan X o} {N' : ObjectsSpan X o'} {θ : ⦋a'⦌ ⟶ ⦋a⦌} (F : ObjectsSpan.Map N N' θ)
    {W : S.obj (op (biIndex a 1))} {w : S.obj (op (biIndex a' 1))}
    (e : S.map (biHom (K := biIndex a 1) θ (𝟙 ⦋1⦌)).op W = w) (hw : IsOver μ o' w)
    (r : Fin 2) {p : N.space.Obj}
    (hp : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op W) p) :
    IsRow μ N' (S.map (biHom (K := biIndex a' 1) (𝟙 ⦋a'⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op w) (objMap F.spaceMap p) := by
  subst e
  rw [map_row_segments]
  exact hp.comap F ((congrArg (IsOver μ o') (map_row_segments θ _ W)).mp (hw.map μ _))

end Rows

variable {X : NUpleSimplicialSpace.{0} 3}
  {μ μ' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}

/-- A cell lies over the objects of `o` at its objects. -/
theorem isOver_comp_obj {o : Fin 3 → X.Obj}
    (hμ : ∀ v : rightModuleCells₂.obj (op (biIndex 0 0)),
      IsOver μ (fun _ => o ((gridOf v).obj 0)) v)
    {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b))) {o' : Fin (a + 1) → X.Obj}
    (ho : ∀ i, o ((gridOf w).obj i) = o' i) : IsOver μ o' w :=
  (congrArg (IsOver μ · w) (funext ho)).mp
    (isOver_objects (o := fun u => o ((gridOf u).obj 0)) hμ w)

-- Values on charts and arrow spaces agree only after unfolding the charts.
set_option maxHeartbeats 2000000 in
/-- **Whiskering by the module, then composing with the action, is bijective on classes up to a
natural corner**, once it is fully faithful after the corner on 2-morphisms. -/
theorem hasWhiskerBijection_of_corner
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (hC : IsCompleteNFoldSegal X)
    (hV : ∀ x y : X.Obj, IsCompleteNFoldSegal (X.homSpace x y))
    (hp : IsProductOverSteps (cellClassesπ μ μ' h)) (o : Fin 3 → X.Obj)
    (hμ : ∀ v : rightModuleCells₂.obj (op (biIndex 0 0)),
      IsOver μ (fun _ => o ((gridOf v).obj 0)) v)
    (e : ∀ {w} (F : StepFrame μ w), hoCat.mk (F.chart h).self ⟶ hoCat.mk (F.chart h).self)
    (he : (CornerFamily.ofSteps h hV e).IsNatural)
    (hG : ∀ (n : ℕ) {w₁ w₃ w₄ : rightModuleCells₂.obj (op (biIndex 1 1))},
      HasShape w₁ 2 0 0 → HasShape w₃ 2 1 0 → HasShape w₄ 2 n 0 →
      ∀ (h₁ : IsOver μ ![o 1, o 2] w₁) (h₃ : IsOver μ ![o 1, o 2] w₃)
        (h₄ : IsOver μ ![o 1, o 2] w₄) {A A' : (arrowsSpan (o 1) (o 1)).space.Obj}
        {B B' E E' U : (arrowsSpan (o 1) (o 2)).space.Obj}
        (τ : SpanPoint (compFirstMap (o 1) (o 1) (o 2)).spaceMap
          (compSecondMap (o 1) (o 1) (o 2)).spaceMap
          (compCompositeMap (o 1) (o 1) (o 2)).spaceMap A B E)
        (τ' : SpanPoint (compFirstMap (o 1) (o 1) (o 2)).spaceMap
          (compSecondMap (o 1) (o 1) (o 2)).spaceMap
          (compCompositeMap (o 1) (o 1) (o 2)).spaceMap A' B' E')
        (hB : IsRow μ (arrowsSpan (o 1) (o 2)) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
          (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₁) B)
        (hB' : IsRow μ (arrowsSpan (o 1) (o 2)) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
          (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₁) B')
        (hE₃ : IsRow μ (arrowsSpan (o 1) (o 2)) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
          (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₃) E')
        (hU : IsRow μ (arrowsSpan (o 1) (o 2)) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
          (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₃) U)
        (hE₄ : IsRow μ (arrowsSpan (o 1) (o 2)) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
          (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₄) E)
        (hU₄ : IsRow μ (arrowsSpan (o 1) (o 2)) (rightModuleCells₂.map (biHom (K := biIndex 1 1)
          (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₄) U)
        (R : rightModuleCells₂.obj (op (biIndex 2 0)))
        (_ : IsRow μ (compsSpan (o 1) (o 1) (o 2)) R τ'.pt)
        (_ : rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op R =
          rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w₁)
        (_ : rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op R =
          rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w₃),
        ∃ ε : 𝟭 (hoCat ((arrowsSpan (o 1) (o 2)).space.homSpace E U)) ⟶ 𝟭 _,
          e ⟨o 1, o 2, h₄, E, U, hE₄, hU₄⟩ =
              ε.app (hoCat.mk (pairSelf μ μ' h (arrowsSpan (o 1) (o 2)) w₄ h₄ E U hE₄ hU₄)) ∧
          ∃ (Φ : hoCat ((arrowsSpan (o 1) (o 1)).space.homSpace A A') ×
              hoCat ((arrowsSpan (o 1) (o 2)).space.homSpace B B') ⥤
                hoCat ((arrowsSpan (o 1) (o 2)).space.homSpace E E'))
            (_ : (hoCat.map (homSpaceMapOfEq (compFirstMap (o 1) (o 1) (o 2)).spaceMap
                τ.fst_eq τ'.fst_eq)).prod'
              (hoCat.map (homSpaceMapOfEq (compSecondMap (o 1) (o 1) (o 2)).spaceMap
                τ.snd_eq τ'.snd_eq)) ⋙ Φ ≅
              hoCat.map (homSpaceMapOfEq (compCompositeMap (o 1) (o 1) (o 2)).spaceMap
                τ.third_eq τ'.third_eq))
            (Ψ : hoCat ((arrowsSpan (o 1) (o 2)).space.homSpace E E') ×
              hoCat ((arrowsSpan (o 1) (o 2)).space.homSpace E' U) ⥤
                hoCat ((arrowsSpan (o 1) (o 2)).space.homSpace E U))
            (_ : (hoCat.map ((arrowsSpan (o 1) (o 2)).space.compFirst E E' U)).prod'
              (hoCat.map ((arrowsSpan (o 1) (o 2)).space.compSecond E E' U)) ⋙ Ψ ≅
              hoCat.map ((arrowsSpan (o 1) (o 2)).space.compComposite E E' U))
            (G : hoCat ((arrowsSpan (o 1) (o 1)).space.homSpace A A') ⥤
              hoCat ((arrowsSpan (o 1) (o 2)).space.homSpace E U)),
            G = whiskerThen Φ Ψ
              (hoCat.mk (pairSelf μ μ' h (arrowsSpan (o 1) (o 2)) w₁ h₁ B B' hB hB'))
              (hoCat.mk (pairSelf μ μ' h (arrowsSpan (o 1) (o 2)) w₃ h₃ E' U hE₃ hU)) ∧
            ∀ P Q (g : G.obj P ⟶ G.obj Q),
              ∃! f : P ⟶ Q, ε.app (G.obj P) ≫ G.map f = ε.app (G.obj P) ≫ g) :
    HasWhiskerBijection (cellClassesπ μ μ' h) := by
  intro a ha
  refine ⟨(CornerFamily.ofSteps h hV e).Rel,
    CornerFamily.isStepCongruence_rel (kanComplex_rowFillers μ hX) hp he, fun n d hd => ?_⟩
  have hid := isProductOverSteps_id
  obtain ⟨w₀, o₀, o₀', l₀, l₀'⟩ := exists_step_toOne CellElements.one_ne n
    fun h => absurd h (by decide)
  have s₀ : Shaped (𝟙 rightModuleCells₂) w₀ 1 n 1 :=
    shaped_mk o₀ o₀' (l₀.trans (by simp)) (l₀'.trans (by simp))
  let w₁ := (cellClassesπ μ μ' h).app _ (idModule hp 0)
  let w₃ := (cellClassesπ μ μ' h).app _ a
  let w₄ := (cellClassesπ μ μ' h).app _ d
  have s₁ : Shaped (𝟙 rightModuleCells₂) w₁ 2 0 0 := shaped_idModule hp 0
  have s₃ : Shaped (𝟙 rightModuleCells₂) w₃ 2 1 0 := ha
  have s₄ : Shaped (𝟙 rightModuleCells₂) w₄ 2 n 0 := hd
  obtain ⟨W, W₀, W₁⟩ := exists_hcomp hid s₀ s₁
  have s₂ : Shaped (𝟙 rightModuleCells₂) (face W 0 2 (Fin.zero_le _) 0 1 (Fin.zero_le _))
      2 n 1 := by
    rw [← hcomp_face hid W 0 1 2 (Fin.zero_le _) (by decide) 0 1 (Fin.zero_le _), W₀, W₁]
    exact s₀.hcomp hid s₁
  obtain ⟨V, V₀, V₁⟩ := exists_vcomp hid s₂ s₃
  have V₂ : face V 0 1 (Fin.zero_le _) 0 2 (Fin.zero_le _) = w₄ := by
    refine eq_of_hasShape (o := 2) (n := n) (m := 0) ?_ s₄ (by simp)
    rw [← vcomp_face hid V 0 1 (Fin.zero_le _) 0 1 2 (Fin.zero_le _) (by decide), V₀, V₁]
    exact s₂.vcomp hid s₃
  have δs : ∀ {i j : Fin 3} (hij : i ≤ j) (φ : ⦋1⦌ ⟶ ⦋2⦌), φ.toOrderHom 0 = i →
      φ.toOrderHom 1 = j → SimplexCategory.mkOfLe i j hij = φ := by
    intro i j hij φ h0 h1
    exact SimplexCategory.Hom.ext_one_left _ _ h0.symm h1.symm
  have one : SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le _) = 𝟙 ⦋1⦌ :=
    SimplexCategory.Hom.ext_one_left _ _
  let w₂ := face W 0 2 (Fin.zero_le _) 0 1 (Fin.zero_le _)
  have d₀ : rightModuleCells₂.map
      (biHom (K := biIndex 2 1) (SimplexCategory.δ 2) (𝟙 ⦋1⦌)).op W = w₀ :=
    (face_eq_map W (δs _ _ rfl rfl) one).symm.trans W₀
  have d₁ : rightModuleCells₂.map
      (biHom (K := biIndex 2 1) (SimplexCategory.δ 0) (𝟙 ⦋1⦌)).op W = w₁ :=
    (face_eq_map W (δs _ _ rfl rfl) one).symm.trans W₁
  have d₂ : rightModuleCells₂.map
      (biHom (K := biIndex 2 1) (SimplexCategory.δ 1) (𝟙 ⦋1⦌)).op W = w₂ :=
    (face_eq_map W (δs _ _ rfl rfl) one).symm
  have f₂ : rightModuleCells₂.map
      (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 2)).op V = w₂ :=
    (face_eq_map V one (δs _ _ rfl rfl)).symm.trans V₀
  have f₃ : rightModuleCells₂.map
      (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 0)).op V = w₃ :=
    (face_eq_map V one (δs _ _ rfl rfl)).symm.trans V₁
  have f₄ : rightModuleCells₂.map
      (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) (SimplexCategory.δ 1)).op V = w₄ :=
    (face_eq_map V one (δs _ _ rfl rfl)).symm.trans V₂
  have ov : ∀ {w : rightModuleCells₂.obj (op (biIndex 1 1))} {q : Fin 3} {k l : ℕ},
      Shaped (𝟙 rightModuleCells₂) w q k l → IsOver μ ![o 1, o q] w := fun {w} _ _ _ s =>
    isOver_comp_obj hμ w fun i => by
      fin_cases i
      exacts [congrArg o s.obj_zero, congrArg o s.obj_one]
  have hW : IsOver μ ![o 1, o 1, o 2] W := isOver_comp_obj hμ _ fun i => by
    fin_cases i
    exacts [congrArg o ((face_obj_zero (𝟙 rightModuleCells₂) W 0 1 _ 0 1 _).symm.trans
        ((congrArg (fun v => (gridOf v).obj 0) W₀).trans o₀)),
      congrArg o ((face_obj_one (𝟙 rightModuleCells₂) W 0 1 _ 0 1 _).symm.trans
        (by rw [W₀]; exact s₀.obj_one)),
      congrArg o ((face_obj_one (𝟙 rightModuleCells₂) W 1 2 _ 0 1 _).symm.trans
        (by rw [W₁]; exact s₁.obj_one))]
  have hV' : IsOver μ ![o 1, o 2] V := isOver_comp_obj hμ _ fun i => by
    fin_cases i
    exacts [congrArg o ((face_obj_zero (𝟙 rightModuleCells₂) V 0 1 _ 1 2 _).symm.trans
        ((congrArg (fun v => (gridOf v).obj 0) V₁).trans ha.1)),
      congrArg o ((face_obj_one (𝟙 rightModuleCells₂) V 0 1 _ 1 2 _).symm.trans
        (by rw [V₁]; exact s₃.obj_one))]
  refine (exists_isRow μ (compsSpan (o 1) (o 1) (o 2)) _
    (hW.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).elim fun p hp₀ => ?_
  refine (exists_isRow μ (compsSpan (o 1) (o 1) (o 2)) _
    (hW.map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).elim fun q hq₀ => ?_
  refine (exists_isRow μ (arrowsSpan (o 1) (o 2)) _
    ((ov s₃).map μ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).elim fun U hU => ?_
  have hE := hp₀.side (compCompositeMap (o 1) (o 1) (o 2)) d₂ (ov s₂) 0
  have hE' := hq₀.side (compCompositeMap (o 1) (o 1) (o 2)) d₂ (ov s₂) 1
  have hA := hp₀.side (compFirstMap (o 1) (o 1) (o 2)) d₀ (ov s₀) 0
  have hA' := hq₀.side (compFirstMap (o 1) (o 1) (o 2)) d₀ (ov s₀) 1
  have hB := hp₀.side (compSecondMap (o 1) (o 1) (o 2)) d₁ (ov s₁) 0
  have hB' := hq₀.side (compSecondMap (o 1) (o 1) (o 2)) d₁ (ov s₁) 1
  have vrow : ∀ {φ φ' : ⦋1⦌ ⟶ ⦋2⦌} {v v' : rightModuleCells₂.obj (op (biIndex 1 1))} {r r' : Fin 2}
      {T : (arrowsSpan (o 1) (o 2)).space.Obj},
      rightModuleCells₂.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) φ).op V = v →
      rightModuleCells₂.map (biHom (K := biIndex 1 2) (𝟙 ⦋1⦌) φ').op V = v' →
      φ.toOrderHom r = φ'.toOrderHom r' →
      IsRow μ (arrowsSpan (o 1) (o 2)) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op v) T →
      IsRow μ (arrowsSpan (o 1) (o 2)) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r')).op v') T := by
    rintro φ φ' v v' r r' T rfl rfl hr hT
    rw [map_row_steps] at hT ⊢
    rwa [← hr]
  have hE₃ := vrow (r := (1 : Fin 2)) (r' := (0 : Fin 2)) f₂ f₃ rfl hE'
  have hE₄ := vrow (r := (0 : Fin 2)) (r' := (0 : Fin 2)) f₂ f₄ rfl hE
  have hU₄ := vrow (r := (1 : Fin 2)) (r' := (1 : Fin 2)) f₃ f₄ rfl hU
  have R₀ := (map_row_segments (SimplexCategory.δ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) W).symm.trans
    (congrArg _ d₁)
  have R₁ := (map_row_segments (SimplexCategory.δ 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) W).symm.trans
    ((congrArg _ (d₂.trans f₂.symm)).trans ((map_row_steps (SimplexCategory.δ 2) 1 V).trans
      ((map_row_steps (SimplexCategory.δ 0) 0 V).symm.trans (congrArg _ f₃))))
  refine (hG n s₁ s₃ s₄ (ov s₁) (ov s₃) (ov s₄) ⟨p, rfl, rfl, rfl⟩ ⟨q, rfl, rfl, rfl⟩ hB hB' hE₃
    hU hE₄ hU₄ _ hq₀ R₀ R₁).elim fun ε H => ?_
  refine H.2.elim fun Φ HΦ => HΦ.elim fun eΦ HΨ => HΨ.elim fun Ψ HΨ => HΨ.elim fun eΨ HG => ?_
  refine HG.elim fun G HG => ?_
  refine (exists_whiskerComp_pairIso μ μ' h hX (hV (o 1) (o 1)) (hV (o 1) (o 2))
    (hV (o 1) (o 2)) (isCompleteNFoldSegal_apex (isPairSpan_faces hC)) W hW V hV'
    d₀ d₁ d₂ f₂ f₃ f₄ (ov s₀) (ov s₁) (ov s₂) (ov s₃) (ov s₄) hp₀ hq₀ rfl rfl rfl rfl rfl rfl
    hA hA' hB hB' hE hE' hE₃ hU hE₄ hU₄ Φ eΦ Ψ eΨ
    (c₁ := idModule hp 0) (c₃ := a) rfl rfl).elim fun k Hk => Hk.elim fun k' key => ?_
  let F₄ : StepFrame μ w₄ := ⟨o 1, o 2, ov s₄, _, U, hE₄, hU₄⟩
  let φ := pairIso μ μ' h (arrowsSpan (o 1) (o 2)) w₄ (ov s₄) _ U hE₄ hU₄ (hV (o 1) (o 2)) d rfl
  refine (existsUnique_iso_map_comp _ ε (HG.1 ▸ HG.2) k k' φ).elim fun θ hθ huθ => ?_
  have formula : ∀ c (hc : (cellClassesπ μ μ' h).app _ c = w₀), ∃ d', IsWhiskerComp a c d' ∧
      ((CornerFamily.ofSteps h hV e).Rel d' d ↔ ε.app _ ≫ k.hom ≫ (whiskerThen Φ Ψ _ _).map
        (pairIso μ μ' h (arrowsSpan (o 1) (o 1)) w₀ (ov s₀) _ _ hA hA' (hV (o 1) (o 1)) c hc).hom ≫
          k'.hom = ε.app _ ≫ φ.hom) ∧ (∀ d'', IsWhiskerComp a c d'' → d'' = d') := by
    intro c hc
    have sc : Shaped (cellClassesπ μ μ' h) c 1 n 1 := by
      change HasShape _ 1 n 1
      rw [hc]
      exact s₀
    obtain ⟨cW, cV, d', hd', hu, hcW, hcV, hd'₄, g₀, g₁, g₂, g₃, g₄⟩ := exists_whiskerComp_elements
      hp sc ha (W₀.trans hc.symm) W₁ V₀ V₁ V₂
    refine ⟨d', hd', ?_, hu⟩
    have hk := key cW hcW cV hcV c d' g₀ g₁ g₂ g₃ g₄ hc hd'₄
    exact ⟨fun r => (congrArg (ε.app _ ≫ ·) hk).symm.trans
        ((iff_of_eq (congrArg (fun t => t ≫ _ = t ≫ φ.hom) H.1)).1
          (r.comp_classIso_eq F₄ hd'₄ rfl)),
      fun r => CornerFamily.rel_of_comp_classIso_eq F₄ hd'₄ rfl s₄.obj_zero s₄.obj_one
        ((iff_of_eq (congrArg (fun t => t ≫ _ = t ≫ φ.hom) H.1)).2
          ((congrArg (ε.app _ ≫ ·) hk).trans r))⟩
  obtain ⟨c, hc, hcθ⟩ := exists_pairIso_eq μ μ' h (arrowsSpan (o 1) (o 1)) w₀ (ov s₀) _ _ hA hA'
    (hV (o 1) (o 1)) hX θ
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · rw [hc]
    exact s₀
  · obtain ⟨d', hd', hiff, -⟩ := formula c hc
    refine ⟨d', hd', hiff.2 ?_⟩
    rw [hcθ]
    exact hθ
  · rintro c₁ ⟨hc₁, d'', hd'', hR⟩
    have hc₁' : (cellClassesπ μ μ' h).app _ c₁ = w₀ :=
      eq_of_hasShape hc₁ s₀ (by simp)
    obtain ⟨d', -, hiff, huniq⟩ := formula c₁ hc₁'
    obtain rfl := huniq d'' hd''
    exact pairIso_injective μ μ' h (arrowsSpan (o 1) (o 1)) w₀ (ov s₀) _ _ hA hA'
      (hV (o 1) (o 1)) ((huθ _ (hiff.1 hR)).trans hcθ.symm)

end HigherFusion
