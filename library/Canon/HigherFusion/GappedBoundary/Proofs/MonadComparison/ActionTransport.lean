import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairSpan
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.HomotopicModules
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MonadHomotopy
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WitnessPaths

/-!
# Modules with conjugate actions

Two strict right modules over the same objects are given, with isomorphisms of their letters that
conjugate the two actions. Moving the second to the rows of the first gives a class over the
action, and if whiskering by the module followed by it is bijective up to a congruence, the two
monads are homotopic.

## Main results

* `HigherFusion.HasWhiskerBijection`: whiskering and acting is bijective up to a congruence.
* `HigherFusion.valueArrow`: the value at a step, as an arrow between its rows.
* `HigherFusion.EdgeHomotopy.eq_rowMorphism_of_sides`: an arrow of witnesses is determined by
  its two sides.
* `HigherFusion.EdgeHomotopy.exists_cellClassesπ_eq_of_conjugate`: the class over a step.
* `HigherFusion.π₀_mk_monad_eq_of_conjugate_actions`
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open Canon (MultiSimplex IsInjectivelyFibrant)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- For every element over an action step there is a congruence up to which whiskering by the
module followed by it is bijective. -/
def HasWhiskerBijection {D : (MultiSimplex 2)ᵒᵖ ⥤ Type} (p : D ⟶ rightModuleCells₂) : Prop :=
  ∀ a : D.obj (op (biIndex 1 1)), HasShape (p.app _ a) 2 1 0 →
    ∃ R, CellElements.IsStepCongruence p R ∧
      ∀ (n : ℕ) (d : D.obj (op (biIndex 1 1))), HasShape (p.app _ d) 2 n 0 →
        ∃! c : D.obj (op (biIndex 1 1)),
          HasShape (p.app _ c) 1 n 1 ∧ ∃ d', IsWhiskerComp a c d' ∧ R d' d

/-- A cell lies over the objects of its vertices. -/
theorem isOver_objects {ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    {o : rightModuleCells₂.obj (op (biIndex 0 0)) → X.Obj}
    (h : ∀ u, IsOver ν (fun _ => o u) u) {a b : ℕ}
    (w : rightModuleCells₂.obj (op (biIndex a b))) :
    IsOver ν (fun v => o (rightModuleCells₂.map (biHom (K := biIndex a b)
      (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0)).op w)) w := by
  refine isOver_of_vertices fun v => ?_
  rw [show rightModuleCells₂.map (biHom (K := biIndex a b) (SimplexCategory.const ⦋0⦌ ⦋a⦌ v)
      (𝟙 ⦋b⦌)).op w = rightModuleCells₂.map (biHom (K := biIndex 0 0) (𝟙 ⦋0⦌)
        (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)).op (rightModuleCells₂.map (biHom (K := biIndex a b)
          (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0)).op w) from
    cell_eq_of_obj_eq rfl rfl]
  exact (h _).map ν _

variable {S : (MultiSimplex 2)ᵒᵖ ⥤ Type} in
/-- The value at a cell with one step, as an arrow between its rows. -/
def valueArrow (μ : S ⋙ discrete ⟶ (truncation 2 1).obj X) {a : ℕ} {o : Fin (a + 1) → X.Obj}
    (N : ObjectsSpan X o) (w : S.obj (op (biIndex a 1))) (hw : IsOver μ o w) {A T : N.space.Obj}
    (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
    (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T) : hoCat.mk A ⟶ hoCat.mk T :=
  hoCat.homMk (pairsChart μ μ (fun _ _ => rfl) N w hw A T hA hT).self

namespace EdgeHomotopy

variable {S : (MultiSimplex 2)ᵒᵖ ⥤ Type} {μ μ' ν : S ⋙ discrete ⟶ (truncation 2 1).obj X}

/-- The two sides of the witnesses are their pairs. -/
theorem isEquivalence_sides (hX : IsCompleteNFoldSegal X) (x y z : X.Obj) :
    (Functor.prod' (hoCat.map (compFirstMap x y z).spaceMap)
      (hoCat.map (compSecondMap x y z).spaceMap)).IsEquivalence := by
  have key : ∀ {P A B : NUpleSimplicialSpace.{0} 2} {f f' : P ⟶ A} {g g' : P ⟶ B},
      f = f' → g = g' → (Functor.prod' (hoCat.map f) (hoCat.map g)).IsEquivalence →
        (Functor.prod' (hoCat.map f') (hoCat.map g')).IsEquivalence := by
    intro P A B f f' g g' hf hg h
    subst hf hg
    exact h
  exact key (P := (compsSpan x y z).space) (f := X.compFirst x y z) (g := X.compSecond x y z)
    rfl rfl (BraidedDualizability.Reading.isPairSpan_comp (n := 1) hX x y z).isEquivalence

/-- **An arrow of witnesses is determined by its two sides.** -/
theorem eq_rowMorphism_of_sides (H : EdgeHomotopy μ ν) (hX : IsCompleteNFoldSegal X)
    {x y z : X.Obj} {u : S.obj (op (biIndex 2 0))} {p q : (compsSpan x y z).space.Obj}
    (hp : IsRow μ (compsSpan x y z) u p) (hq : IsRow ν (compsSpan x y z) u q)
    (h₂ : IsOver μ ![x, y] (S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 2) (𝟙 ⦋0⦌)).op u))
    (h₀ : IsOver μ ![y, z] (S.map (biHom (K := biIndex 2 0) (SimplexCategory.δ 0) (𝟙 ⦋0⦌)).op u))
    (θ : hoCat.mk p ⟶ hoCat.mk q)
    (e₂ : (hoCat.map (compFirstMap x y z).spaceMap).map θ =
      H.rowMorphism (hp.comap (compFirstMap x y z) h₂)
        (hq.comap (compFirstMap x y z) (H.isOver h₂)))
    (e₀ : (hoCat.map (compSecondMap x y z).spaceMap).map θ =
      H.rowMorphism (hp.comap (compSecondMap x y z) h₀)
        (hq.comap (compSecondMap x y z) (H.isOver h₀))) :
    θ = H.rowMorphism hp hq := by
  have := isEquivalence_sides hX x y z
  refine (Functor.prod' (hoCat.map (compFirstMap x y z).spaceMap)
    (hoCat.map (compSecondMap x y z).spaceMap)).map_injective (Prod.ext ?_ ?_)
  · exact e₂.trans (H.map_rowMorphism (compFirstMap x y z) hp hq h₂).symm
  · exact e₀.trans (H.map_rowMorphism (compSecondMap x y z) hp hq h₀).symm

/-- **Conjugate values at a step give a class over it.** If the isomorphisms of the rows conjugate
the value of the first map to that of a map homotopic to the second, the classes over the step are
not empty. -/
theorem exists_cellClassesπ_eq_of_conjugate (H : EdgeHomotopy μ' ν)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k) {a : ℕ}
    {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o) (hN : IsCompleteNFoldSegal N.space)
    (hK : ∀ k, SSet.KanComplex (N.space.obj k)) (w : S.obj (op (biIndex a 1)))
    (hw : IsOver μ o w) {A T A' T' : N.space.Obj}
    (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
    (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)
    (hA' : IsRow ν N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A')
    (hT' : IsRow ν N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T')
    (e : valueArrow μ N w hw hA hT ≫
        H.rowMorphism (hT.of_app_eq (h (op (biIndex 0 0)) (.inl rfl))
          (h (op (biIndex a 0)) (.inr rfl))) hT' =
      H.rowMorphism (hA.of_app_eq (h (op (biIndex 0 0)) (.inl rfl))
          (h (op (biIndex a 0)) (.inr rfl))) hA' ≫
        valueArrow ν N w
          (H.isOver (hw.of_app_eq (h (op (biIndex 0 1)) (.inl rfl)))) hA' hT') :
    ∃ c, (cellClassesπ μ μ' h).app (op (biIndex a 1)) c = w := by
  have := H.isIso_rowMorphism hK (hT.of_app_eq (h (op (biIndex 0 0)) (.inl rfl))
    (h (op (biIndex a 0)) (.inr rfl))) hT'
  refine exists_cellClassesπ_eq_of_homMk_eq μ μ' h N hN w hw hA hT ?_
  rw [← cancel_mono (H.rowMorphism (hT.of_app_eq (h (op (biIndex 0 0)) (.inl rfl))
    (h (op (biIndex a 0)) (.inr rfl))) hT')]
  unfold valueArrow at e
  rw [pairsChart_self] at e ⊢
  have h2 := H.homMk_pairsChart_comp μ h w hw hA hT hA' hT'
  rw [e]
  exact h2.symm

end EdgeHomotopy

/-- **Monads with conjugate actions on one module are homotopic.** The hypothesis on the action is
stated for every homotopy with the given isomorphisms at the letters, and that on whiskering for
every module with the rows of the first. -/
theorem π₀_mk_monad_eq_of_conjugate_actions (hn : IsNCategory X) (hX : IsInjectivelyFibrant X)
    (hB : IsInjectivelyFibrant ((truncation 2 1).obj X))
    (hS : IsNUpleSegal ((truncation 2 1).obj X))
    (o : rightModuleCells₂.obj (op (biIndex 0 0)) → X.Obj)
    (ρ ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (hρ : ∀ u, IsOver ρ (fun _ => o u) u) (hν : ∀ u, IsOver ν (fun _ => o u) u)
    {P Q : ∀ w : rightModuleCells₂.obj (op (biIndex 1 0)), (X.homSpace
      (o (rightModuleCells₂.map
        (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).op w))
      (o (rightModuleCells₂.map
        (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op w))).Obj}
    (hP : ∀ w, IsRow ρ (arrowsSpan _ _) w (P w)) (hQ : ∀ w, IsRow ν (arrowsSpan _ _) w (Q w))
    (ψ : ∀ w : rightModuleCells₂.obj (op (biIndex 1 0)),
      w.1.len 0 0 (Fin.last _) (Fin.zero_le _) = 1 → (hoCat.mk (P w) ≅ hoCat.mk (Q w)))
    (w : rightModuleCells₂.obj (op (biIndex 1 1))) (hw₂ : HasShape w 2 1 0) {x y : X.Obj}
    (hw : IsOver ρ ![x, y] w) {A T A' T' : (arrowsSpan x y).space.Obj}
    (hA : IsRow ρ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
    (hT : IsRow ρ (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)
    (hA' : IsRow ν (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A')
    (hT' : IsRow ν (arrowsSpan x y) (rightModuleCells₂.map (biHom (K := biIndex 1 1) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T')
    (hact : ∀ (ν' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
      (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → ρ.app k = ν'.app k) (H : EdgeHomotopy ν' ν),
      (∀ u hu, H.rowMorphism ((hP u).of_app_eq (h (op (biIndex 0 0)) (.inl rfl))
          (h (op (biIndex 1 0)) (.inr rfl))) (hQ u) = (ψ u hu).hom) →
        valueArrow ρ (arrowsSpan x y) w hw hA hT ≫
            H.rowMorphism (hT.of_app_eq (h (op (biIndex 0 0)) (.inl rfl))
              (h (op (biIndex 1 0)) (.inr rfl))) hT' =
          H.rowMorphism (hA.of_app_eq (h (op (biIndex 0 0)) (.inl rfl))
              (h (op (biIndex 1 0)) (.inr rfl))) hA' ≫
            valueArrow ν (arrowsSpan x y) w
              (H.isOver (hw.of_app_eq (h (op (biIndex 0 1)) (.inl rfl)))) hA' hT')
    (hbij : ∀ (ν' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
      (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → ρ.app k = ν'.app k),
      HasWhiskerBijection (cellClassesπ ρ ν' h)) :
    SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerRight monadCells₂Incl discrete ≫ ρ)) =
      SSet.π₀.mk
        (coherentNat.ofNatTrans (Functor.whiskerRight monadCells₂Incl discrete ≫ ν)) := by
  have hV : ∀ x y : X.Obj, IsCompleteNFoldSegal (X.homSpace x y) := fun x y => (hn.2 x y).1
  have hKan : ∀ k, SSet.KanComplex (X.obj k) := fun k => hn.1.1.kanComplex_level k
  obtain ⟨ν', h, H, hπ, hψ⟩ := exists_homotopic_of_arrowIsos hX hB hS hV o ρ ν hρ hν hP hQ ψ
  obtain ⟨a, ha⟩ := H.exists_cellClassesπ_eq_of_conjugate h (a := 1) (arrowsSpan x y) (hV x y)
    (fun k => (hV x y).1.kanComplex_level k) w hw hA hT hA' hT' (hact ν' h H hψ)
  have hobj : ∀ u : rightModuleCells₂.obj (op (biIndex 1 1)), ∃ x y, IsOver ρ ![x, y] u :=
    fun u => ⟨o (rightModuleCells₂.map (biHom (K := biIndex 1 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op u),
      o (rightModuleCells₂.map (biHom (K := biIndex 1 1) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op u),
      fun v => by fin_cases v <;> exact isOver_objects hρ u _⟩
  have hs : HasShape ((cellClassesπ ρ ν' h).app _ a) 2 1 0 := by rw [ha]; exact hw₂
  obtain ⟨R, hR, hu⟩ := hbij ν' h a hs
  refine (π₀_mk_monad_eq_of_whiskerComp hS ρ ν' h
    (isWeakEquivalence_toComponents_cellPaths_step ρ ν' h hn hKan hobj) hR a hs
    hu).trans ?_
  have key := congrArg (SSet.mapπ₀ (coherentNat.precomp
    (Functor.whiskerRight monadCells₂Incl discrete) ((truncation 2 1).obj X))) hπ
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans,
    coherentNat.precomp_ofNatTrans] at key
  exact key

end HigherFusion
