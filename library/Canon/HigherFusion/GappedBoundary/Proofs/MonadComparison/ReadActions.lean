import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ConjugateActions
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovedAction
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ShapeTruncation
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.TruncationFibrant
import Canon.TangleGeneral.Targets.Proofs.Truncation

/-!
# Monads of modules with conjugate actions

Two strict right modules over the same two objects are given. If isomorphisms of their letters
and of their module arrows conjugate their actions read in the homotopy bicategory, and whiskering
and acting is bijective, their monads are homotopic.

* `HigherFusion.π₀_mk_monad_eq_of_readAct`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open CobordismLow.DualLink
open Canon (MultiSimplex IsInjectivelyFibrant)
open HigherFusion.SplitColimits (readIso₃)
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- The monad of the truncation is the truncation of the monad. -/
theorem whiskerRight_monadCells₂Incl_truncation (m : rightModuleShape ⟶ X) :
    Functor.whiskerRight monadCells₂Incl discrete ≫ (truncation 2 1).map m =
      (truncation 2 1).map (monadToRightModule ≫ m) :=
  rfl

/-- An isomorphism at a one-letter cell, for given names of its ends and of the rows. -/
theorem exists_rowIso {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    {μ ν : S ⋙ discrete ⟶ (truncation 2 1).obj X} {x y x' y' : X.Obj}
    {w v : S.obj (op (biIndex 1 0))} (e : w = v) (ex : x = x') (ey : y = y')
    {A A' : (arrowsSpan x y).space.Obj} (rA : IsRow μ (arrowsSpan x y) w A)
    (rA' : IsRow ν (arrowsSpan x y) w A')
    {B B' : (arrowsSpan x' y').space.Obj} (rB : IsRow μ (arrowsSpan x' y') v B)
    (rB' : IsRow ν (arrowsSpan x' y') v B') (ψ : hoCat.mk B ≅ hoCat.mk B') :
    ∃ i : hoCat.mk A ≅ hoCat.mk A', ∀ (μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X)
      (h₀ : μ.app (op (biIndex 0 0)) = μ'.app (op (biIndex 0 0)))
      (h₁ : μ.app (op (biIndex 1 0)) = μ'.app (op (biIndex 1 0))) (H : EdgeHomotopy μ' ν),
      H.rowMorphism (rA.of_app_eq h₀ h₁) rA' = i.hom →
        ψ.hom = H.rowMorphism (rB.of_app_eq h₀ h₁) rB' := by
  subst e ex ey
  obtain rfl := rA.unique rB
  obtain rfl := rA'.unique rB'
  exact ⟨ψ, fun _ _ _ _ h => h.symm⟩

/-- The morphism of a homotopy at a row does not depend on the name of the cell. -/
theorem EdgeHomotopy.rowMorphism_congr {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    {μ ν : S ⋙ discrete ⟶ (truncation 2 1).obj X} (H : EdgeHomotopy μ ν) {a : ℕ}
    {o : Fin (a + 1) → X.Obj} {N : ObjectsSpan X o} {v v' : S.obj (op (biIndex a 0))} (e : v = v')
    {A A' : N.space.Obj} (hA : IsRow μ N v A) (hA' : IsRow ν N v A') (hB : IsRow μ N v' A)
    (hB' : IsRow ν N v' A') : H.rowMorphism hA hA' = H.rowMorphism hB hB' := by
  subst e
  rfl

variable {o : Fin 3 → X.Obj} {u s : X.Obj}

/-- **Isomorphisms at the letters** of two modules from those at the letter of the monad and at
the arrow of the module. -/
theorem exists_letterIsos {ρ ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    (ou : o 1 = u) (os : o 2 = s) {W : rightModuleCells₂.obj (op (biIndex 2 0))}
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1)
    (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (hclass : ∀ v : rightModuleCells₂.obj (op (biIndex 1 0)),
      v.1.len 0 0 (Fin.last _) (Fin.zero_le _) = 1 →
        v = rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W ∨
        v = rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W)
    {t t' : (X.homSpace u u).Obj} {l l' : (X.homSpace u s).Obj}
    (rt : IsRow ρ (arrowsSpan u u) (rightModuleCells₂.map
      (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) t)
    (rt' : IsRow ν (arrowsSpan u u) (rightModuleCells₂.map
      (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) t')
    (rT : IsRow ρ (arrowsSpan u s) (rightModuleCells₂.map
      (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W) l)
    (rT' : IsRow ν (arrowsSpan u s) (rightModuleCells₂.map
      (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W) l')
    (ψ : hoCat.mk t ≅ hoCat.mk t') (φ : hoCat.mk l ≅ hoCat.mk l')
    (P Q : ∀ v : rightModuleCells₂.obj (op (biIndex 1 0)), (X.homSpace
      (o ((rightModuleCells₂.map
        (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).op v).1.obj
          (0 : Fin 1)))
      (o ((rightModuleCells₂.map
        (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op v).1.obj
          (0 : Fin 1)))).Obj)
    (hP : ∀ v, IsRow ρ (arrowsSpan _ _) v (P v)) (hQ : ∀ v, IsRow ν (arrowsSpan _ _) v (Q v)) :
    ∃ Ψ : ∀ v, v.1.len 0 0 (Fin.last _) (Fin.zero_le _) = 1 →
        (hoCat.mk (P v) ≅ hoCat.mk (Q v)),
      ∀ v hv (μ' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X) h₀ h₁
        (H : EdgeHomotopy μ' ν),
        H.rowMorphism ((hP v).of_app_eq h₀ h₁) (hQ v) = (Ψ v hv).hom →
          (v = rightModuleCells₂.map
              (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W →
            ψ.hom = H.rowMorphism (rt.of_app_eq h₀ h₁) rt') ∧
          (v = rightModuleCells₂.map
              (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W →
            φ.hom = H.rowMorphism (rT.of_app_eq h₀ h₁) rT') := by
  have ne : rightModuleCells₂.map
        (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W ≠
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W :=
    fun h => by
      have h' : W.1.obj (1 : Fin 3) = W.1.obj (2 : Fin 3) :=
        congrArg (fun c : rightModuleCells₂.obj (op (biIndex 1 0)) => c.1.obj (1 : Fin 2)) h
      rw [hW₁, hW₂] at h'
      exact absurd h' (by decide)
  have ends : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) (i : Fin 2),
      (rightModuleCells₂.map (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
        (𝟙 ⦋0⦌)).op (rightModuleCells₂.map (biHom (K := biIndex 2 0) θ (𝟙 ⦋0⦌)).op W)).1.obj
          (0 : Fin 1) = W.1.obj (θ.toOrderHom i) :=
    fun θ i => rfl
  obtain ⟨i₂, hi₂⟩ := exists_rowIso
    (Eq.refl (rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W))
    ((congrArg o ((ends (SimplexCategory.δ 2) 0).trans hW₀)).trans ou)
    ((congrArg o ((ends (SimplexCategory.δ 2) 1).trans hW₁)).trans ou) (hP _) (hQ _) rt rt' ψ
  obtain ⟨i₀, hi₀⟩ := exists_rowIso
    (Eq.refl (rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W))
    ((congrArg o ((ends (SimplexCategory.δ 0) 0).trans hW₁)).trans ou)
    ((congrArg o ((ends (SimplexCategory.δ 0) 1).trans hW₂)).trans os) (hP _) (hQ _) rT rT' φ
  suffices h : ∀ v : rightModuleCells₂.obj (op (biIndex 1 0)),
      v.1.len 0 0 (Fin.last _) (Fin.zero_le _) = 1 → ∃ i : hoCat.mk (P v) ≅ hoCat.mk (Q v),
        ∀ (μ' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X) h₀ h₁
          (H : EdgeHomotopy μ' ν), H.rowMorphism ((hP v).of_app_eq h₀ h₁) (hQ v) = i.hom →
            (v = rightModuleCells₂.map
                (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W →
              ψ.hom = H.rowMorphism (rt.of_app_eq h₀ h₁) rt') ∧
            (v = rightModuleCells₂.map
                (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W →
              φ.hom = H.rowMorphism (rT.of_app_eq h₀ h₁) rT') by
    choose Ψ hΨ using h
    exact ⟨Ψ, hΨ⟩
  intro v hv
  rcases hclass v hv with rfl | rfl
  · exact ⟨i₂, fun μ' h₀ h₁ H h => ⟨fun _ => hi₂ μ' h₀ h₁ H h, fun e => absurd e ne⟩⟩
  · exact ⟨i₀, fun μ' h₀ h₁ H h => ⟨fun e => absurd e.symm ne, fun _ => hi₀ μ' h₀ h₁ H h⟩⟩

/-- **Monads of modules with conjugate actions are homotopic.** -/
theorem π₀_mk_monad_eq_of_readAct (fX : IsInjectivelyFibrant X) (hX : IsCompleteNFoldSegal X)
    (hn : IsNCategory X) (ou : o 1 = u) (os : o 2 = s) (m m' : rightModuleShape ⟶ X)
    (ρ ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (hm : ρ = (truncation 2 1).map m) (hm' : ν = (truncation 2 1).map m')
    (hρ : ∀ c : rightModuleCells₂.obj (op (biIndex 0 0)),
      IsOver ρ (fun _ => o (c.1.obj (0 : Fin 1))) c)
    (hν : ∀ c : rightModuleCells₂.obj (op (biIndex 0 0)),
      IsOver ν (fun _ => o (c.1.obj (0 : Fin 1))) c)
    {W : rightModuleCells₂.obj (op (biIndex 2 0))} {w : rightModuleCells₂.obj (op (biIndex 1 1))}
    (hW₀ : W.1.obj (0 : Fin 3) = 1) (hW₁ : W.1.obj (1 : Fin 3) = 1)
    (hW₂ : W.1.obj (2 : Fin 3) = 2)
    (hl₀ : W.1.len 0 (0 : Fin 3) (1 : Fin 3) (Fin.zero_le _) = 1)
    (hl₁ : W.1.len 0 (1 : Fin 3) (2 : Fin 3) (by decide) = 1) (hw₂ : HasShape w 2 1 0)
    (e₀ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 1) (𝟙 ⦋0⦌)).op W)
    (e₁ : rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w =
      rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W)
    (hclass : ∀ v : rightModuleCells₂.obj (op (biIndex 1 0)),
      v.1.len 0 0 (Fin.last _) (Fin.zero_le _) = 1 →
        v = rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W ∨
        v = rightModuleCells₂.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op W)
    {p q : (X.compSpace u u s).Obj}
    (hp : IsRow ρ (compsSpan u u s) W p)
    (hq : IsRow ν (compsSpan u u s) W q)
    {t t' : (X.homSpace u u).Obj} {l l' tl tl' : (X.homSpace u s).Obj}
    (pa : objMap (X.compFirst u u s) p = t) (pb : objMap (X.compSecond u u s) p = l)
    (pd : objMap (X.compComposite u u s) p = tl) (qa : objMap (X.compFirst u u s) q = t')
    (qb : objMap (X.compSecond u u s) q = l') (qd : objMap (X.compComposite u u s) q = tl')
    (hw : IsOver ρ ![u, s] w)
    (hw' : IsOver ν ![u, s] w)
    (rA : IsRow ρ (arrowsSpan u s) (rightModuleCells₂.map
      (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) tl)
    (rT : IsRow ρ (arrowsSpan u s) (rightModuleCells₂.map
      (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) l)
    (rA' : IsRow ν (arrowsSpan u s) (rightModuleCells₂.map
      (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) tl')
    (rT' : IsRow ν (arrowsSpan u s) (rightModuleCells₂.map
      (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) l')
    (rt : IsRow ρ (arrowsSpan u u) (rightModuleCells₂.map
      (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) t)
    (rt' : IsRow ν (arrowsSpan u u) (rightModuleCells₂.map
      (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op W) t')
    {θ : hoCat.mk tl ⟶ hoCat.mk l}
    (hθ : θ = valueArrow ρ (arrowsSpan u s) w hw rA rT)
    {θ' : hoCat.mk tl' ⟶ hoCat.mk l'}
    (hθ' : θ' = valueArrow ν (arrowsSpan u s) w hw' rA' rT')
    (ψ : hoCat.mk t ≅ hoCat.mk t') (φ : hoCat.mk l ≅ hoCat.mk l')
    (hact : readAct hX pa pb pd θ ≫ (readHom hX (𝟙 X) u s).map φ.hom =
      ((readHom hX (𝟙 X) u u).map ψ.hom ▷ _ ≫ _ ◁ (readHom hX (𝟙 X) u s).map φ.hom) ≫
        readAct hX qa qb qd θ')
    (hbij : ∀ (ν' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
      (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → ρ.app k = ν'.app k),
      HasWhiskerBijection (cellClassesπ ρ ν' h)) :
    SSet.π₀.mk (coherentNat.ofNatTrans (monadToRightModule ≫ m)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (monadToRightModule ≫ m')) := by
  have hS : IsNUpleSegal ((truncation 2 1).obj X) :=
    (TangleGeneral.isNFoldSegal_truncation hX.1).1
  choose P hP using fun v : rightModuleCells₂.obj (op (biIndex 1 0)) =>
    exists_isRow _ (arrowsSpan _ _) v (isOver_letter hρ v)
  choose Q hQ using fun v : rightModuleCells₂.obj (op (biIndex 1 0)) =>
    exists_isRow _ (arrowsSpan _ _) v (isOver_letter hν v)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ∀ v, v.1.len 0 0 (Fin.last _) (Fin.zero_le _) = 1 →
      (hoCat.mk (P v) ≅ hoCat.mk (Q v)), _ :=
    exists_letterIsos ou os hW₀ hW₁ hW₂ hclass rt rt' (e₁ ▸ rT) (e₁ ▸ rT') ψ φ P Q hP hQ
  refine π₀_mk_eq_of_truncation ?_
  rw [← whiskerRight_monadCells₂Incl_truncation, ← whiskerRight_monadCells₂Incl_truncation]
  subst hm hm'
  refine π₀_mk_monad_eq_of_conjugate_actions hn fX (isInjectivelyFibrant_truncation fX) hS
    (fun c => o (c.1.obj (0 : Fin 1))) _ _ hρ hν hP hQ Ψ w hw₂ hw rA rT rA' rT'
    (fun ν' h H hH => ?_) hbij
  have h₀ := h (op (biIndex 0 0)) (.inl rfl)
  have h₁ := h (op (biIndex 1 0)) (.inr rfl)
  have h₂ := h (op (biIndex 2 0)) (.inr rfl)
  have hψ := ((hΨ _ hl₀) ν' h₀ h₁ H (hH _ hl₀)).1 rfl
  have hφ := ((hΨ _ hl₁) ν' h₀ h₁ H (hH _ hl₁)).2 rfl
  have hφ'' : φ.hom = H.rowMorphism (rT.of_app_eq h₀ h₁) rT' :=
    hφ.trans (H.rowMorphism_congr e₁.symm _ _ _ _)
  refine (congrArg (_ ≫ ·) hφ''.symm).trans ?_
  exact H.comp_rowMorphism_of_readAct hX (hp.of_app_eq h₀ h₂) hq pa pb pd qa qb qd
    (rt.of_app_eq h₀ h₁) rt' e₁ e₀ (rT.of_app_eq h₀ h₁) rT' (rA.of_app_eq h₀ h₁) rA' hψ
    hφ'' rfl (hθ ▸ hθ' ▸ hact)

end HigherFusion

end
