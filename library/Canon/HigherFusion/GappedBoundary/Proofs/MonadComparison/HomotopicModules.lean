import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.HomotopyPaths
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.RowsHomotopy

/-!
# Modules with isomorphic letters

Two strict right modules over the same objects are given, with an isomorphism between their
1-morphisms at each letter. The second is homotopic to one with the rows of the first, by a
homotopy whose isomorphisms at the letters are the given ones. If the values at a step then give
one morphism of the homotopy category, there is a class over that step.

## Main results

* `HigherFusion.exists_homotopic_of_arrowIsos`
* `HigherFusion.exists_cellClassesπ_eq_of_homMk_eq`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink FusionFieldTheory
open Canon (MultiSimplex IsInjectivelyFibrant)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- The objects of a cell are those of its vertices. -/
theorem isOver_of_vertices {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    {μ : S ⋙ discrete ⟶ (truncation 2 1).obj X} {a b : ℕ} {o : Fin (a + 1) → X.Obj}
    {w : S.obj (op (biIndex a b))}
    (h : ∀ v, IsOver μ (fun _ => o v)
      (S.map (biHom (K := biIndex a b) (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 ⦋b⦌)).op w)) :
    IsOver μ o w := fun v => by
  refine (h v 0).trans (congrArg ((μ.app (op (biIndex 0 b))).app (op ⦋0⦌)) ?_)
  rw [← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun t => S.map (Quiver.Hom.op t) w) (funext fun i => by fin_cases i <;> rfl)

/-- The letter of a one-letter cell lies over the objects of its two ends. -/
theorem isOver_letter {ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    {o : rightModuleCells₂.obj (op (biIndex 0 0)) → X.Obj}
    (h : ∀ u, IsOver ν (fun _ => o u) u) (w : rightModuleCells₂.obj (op (biIndex 1 0))) :
    IsOver ν ![o (rightModuleCells₂.map
        (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).op w),
      o (rightModuleCells₂.map
        (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op w)] w :=
  isOver_of_vertices fun v => by fin_cases v <;> exact h _

/-- An object over itself. -/
theorem isOver_self {ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    {o : Fin 1 → X.Obj} {u : rightModuleCells₂.obj (op (biIndex 0 0))} (h : IsOver ν o u) :
    (nestedMap X 0 0).app (op ⦋0⦌) ((X.map (toZero ((consFunctor 2).obj
        (⦋0⦌, (consFunctor 1).obj (⦋0⦌, zeroIndex 1)))).op).app (op ⦋0⦌) (o 0)) =
      (ν.app (op (biIndex 0 0))).app (op ⦋0⦌) u :=
  (h 0).trans (congrArg _ ((congrArg (fun t => rightModuleCells₂.map (Quiver.Hom.op t) u)
    (funext fun i => by fin_cases i <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _ :
      biHom (K := biIndex 0 0) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌) = 𝟙 _)).trans
    (rightModuleCells₂.map_id_apply _ u)))

/-- The ends of the edge of a path. -/
theorem δ_yonedaEquiv_eq {K : SSet.{0}} (p : Δ[1] ⟶ K) (c : K _⦋0⦌) :
    (intervalVertex 0 ≫ p = SSet.const c → K.δ 1 (SSet.yonedaEquiv p) = c) ∧
      (intervalVertex 1 ≫ p = SSet.const c → K.δ 0 (SSet.yonedaEquiv p) = c) := by
  constructor <;> intro hc
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
    exact (congrArg SSet.yonedaEquiv hc).trans (SSet.yonedaEquiv_const c)
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]
    exact (congrArg SSet.yonedaEquiv hc).trans (SSet.yonedaEquiv_const c)

/-- Components of paths do not depend on the names of the ends. -/
theorem π₀_mk_pathVertex_congr {K : SSet.{0}} {a a' b b' : K _⦋0⦌} (ha : a = a') (hb : b = b')
    {A C : Δ[1] ⟶ K} {p₀ : intervalVertex 0 ≫ A = SSet.const a}
    {p₁ : intervalVertex 1 ≫ A = SSet.const b} {q₀ : intervalVertex 0 ≫ C = SSet.const a}
    {q₁ : intervalVertex 1 ≫ C = SSet.const b}
    (h : SSet.π₀.mk (pathVertex A p₀ p₁) = SSet.π₀.mk (pathVertex C q₀ q₁))
    {r₀ : intervalVertex 0 ≫ A = SSet.const a'} {r₁ : intervalVertex 1 ≫ A = SSet.const b'}
    {s₀ : intervalVertex 0 ≫ C = SSet.const a'} {s₁ : intervalVertex 1 ≫ C = SSet.const b'} :
    SSet.π₀.mk (pathVertex A r₀ r₁) = SSet.π₀.mk (pathVertex C s₀ s₁) := by
  subst ha hb
  exact h

variable (hX : IsInjectivelyFibrant X) (hB : IsInjectivelyFibrant ((truncation 2 1).obj X))
  (hS : IsNUpleSegal ((truncation 2 1).obj X))
  (hV : ∀ x y : X.Obj, IsCompleteNFoldSegal (X.homSpace x y))
  (o : rightModuleCells₂.obj (op (biIndex 0 0)) → X.Obj)

include hX hB hS hV

/-- **A module is homotopic to one with given rows**, by a homotopy with given isomorphisms at
the letters. -/
theorem exists_homotopic_of_arrowIsos
    (ρ ν : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (hρ : ∀ u, IsOver ρ (fun _ => o u) u) (hν : ∀ u, IsOver ν (fun _ => o u) u)
    {P Q : ∀ w : rightModuleCells₂.obj (op (biIndex 1 0)), (X.homSpace
      (o (rightModuleCells₂.map
        (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).op w))
      (o (rightModuleCells₂.map
        (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op w))).Obj}
    (hP : ∀ w, IsRow ρ (arrowsSpan _ _) w (P w)) (hQ : ∀ w, IsRow ν (arrowsSpan _ _) w (Q w))
    (ψ : ∀ w : rightModuleCells₂.obj (op (biIndex 1 0)),
      w.1.len 0 0 (Fin.last _) (Fin.zero_le _) = 1 → (hoCat.mk (P w) ≅ hoCat.mk (Q w))) :
    ∃ (ν' : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
      (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → ρ.app k = ν'.app k) (H : EdgeHomotopy ν' ν),
      SSet.π₀.mk (coherentNat.ofNatTrans ν') = SSet.π₀.mk (coherentNat.ofNatTrans ν) ∧
        ∀ w hw, H.rowMorphism ((hP w).of_app_eq (h (op (biIndex 0 0)) (.inl rfl))
            (h (op (biIndex 1 0)) (.inr rfl))) (hQ w) = (ψ w hw).hom := by
  have paths : ∀ w hw, ∃ (e : Δ[1] ⟶ (X.curry.obj (op ⦋1⦌)).obj (op (arrowIndex 0)))
      (he : e ≫ endsAt (op (arrowIndex 0)) = SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫
        endsPoint (op (arrowIndex 0))
          (o (rightModuleCells₂.map
            (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌)).op w))
          (o (rightModuleCells₂.map
            (biHom (K := biIndex 1 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌)).op w))),
      intervalVertex 0 ≫ e = SSet.const ((unnestedMap X 1 0).app (op ⦋0⦌)
        ((ρ.app (op (biIndex 1 0))).app (op ⦋0⦌) w)) ∧
      intervalVertex 1 ≫ e = SSet.const ((unnestedMap X 1 0).app (op ⦋0⦌)
        ((ν.app (op (biIndex 1 0))).app (op ⦋0⦌) w)) ∧
      ∃ g₀ g₁, hoCat.homOfPath (X := X.homSpace _ _) (x := P w) (y := Q w)
        (hoPullback.lift he) g₀ g₁ = (ψ w hw).hom := fun w hw => by
    obtain ⟨R, h₀, h₁, hR⟩ := exists_homOfPath_eq (hV _ _) (ψ w hw).hom
    have eP := (hP w).objZero_eq (hP w).1
    have eQ := (hQ w).objZero_eq (hQ w).1
    obtain ⟨e, he, k₀, k₁, e₀, e₁, hc⟩ := exists_strictPath hX
      ((arrowsSpan _ _).const_unnestedMap_vertices ρ w (hP w).1)
      ((arrowsSpan _ _).const_unnestedMap_vertices ν w (hQ w).1)
      (SSet.π₀.mk (pathVertex R (h₀.trans (congrArg SSet.const eP))
        (h₁.trans (congrArg SSet.const eQ))))
    refine ⟨e, he, e₀, e₁, k₀.trans (congrArg SSet.const eP.symm),
      k₁.trans (congrArg SSet.const eQ.symm), ?_⟩
    rw [← hR]
    refine homOfPath_eq_of_π₀_mk_eq ?_
    exact π₀_mk_pathVertex_congr eP.symm eQ.symm hc
  choose e he e₀ e₁ g₀ g₁ hψ using paths
  let B := (truncation 2 1).obj X
  let q₀ (u : rightModuleCells₂.obj (op (biIndex 0 0))) : (B.obj (op (biIndex 0 0))) _⦋1⦌ :=
    (B.obj (op (biIndex 0 0))).σ 0 ((ρ.app (op (biIndex 0 0))).app (op ⦋0⦌) u)
  let q₁ w hw : (B.obj (op (biIndex 1 0))) _⦋1⦌ :=
    SSet.yonedaEquiv (e w hw ≫ nestedMap X 1 0)
  have hround : ∀ (b : ℕ) (c : (B.obj (op (biIndex 1 b))) _⦋0⦌),
      (SSet.const ((unnestedMap X 1 b).app (op ⦋0⦌) c) : Δ[0] ⟶ _) ≫ nestedMap X 1 b =
        SSet.const c := fun b c => (SSet.const_comp _ _).trans (congrArg SSet.const
    (ConcreteCategory.congr_hom (NatTrans.congr_app (unnestedMap_nestedMap X 1 b) (op ⦋0⦌)) c))
  obtain ⟨ν', H, hagree, hH₁, hH₀, hHq₀, hHq₁, hπ⟩ := exists_homotopic_of_rows hB hS ρ ν q₀ q₁
    (by
      intro w hw v
      obtain ⟨i, rfl⟩ : ∃ i : Fin 2, v = biHom (K := biIndex 1 0)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋0⦌) :=
        ⟨(v 0).toOrderHom 0, funext fun j => match j with
          | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x =>
              congrArg ((v 0).toOrderHom) (Subsingleton.elim (α := Fin 1) x 0)))
          | 1 => SimplexCategory.isTerminalZero.hom_ext _ _⟩
      have key := (arrowsSpan _ _).comp_curry_eq (he w hw) i
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc, ← nestedMap_fst, ← Category.assoc, key, Category.assoc]
      refine (congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·) (SSet.const_comp _ _)).trans
        (SSet.comp_const _ _))).trans ?_
      refine Eq.trans ?_ (congrArg ((B.obj (op (biIndex 0 0))).σ 0) ((isOver_letter hρ w) i))
      exact congrArg (fun f => (B.obj (op (biIndex 0 0))).map (Quiver.Hom.op f) _)
        (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
    (fun u => SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)
    (fun u => (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _).trans
      ((isOver_self (hρ u)).symm.trans (isOver_self (hν u))))
    (fun w hw => (δ_yonedaEquiv_eq _ _).1 (by rw [← Category.assoc, e₀, hround]))
    (fun w hw => (δ_yonedaEquiv_eq _ _).2 (by rw [← Category.assoc, e₁, hround]))
  have hobj : ∀ b u, H.app (op (biIndex 0 b)) u =
      (B.obj (op (biIndex 0 b))).σ 0 ((ν'.app (op (biIndex 0 b))).app (op ⦋0⦌) u) := fun b u => by
    let p : biIndex 0 b ⟶ biIndex 0 0 := biHom (K := biIndex 0 0) (𝟙 ⦋0⦌)
      (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)
    let s : biIndex 0 0 ⟶ biIndex 0 b := biHom (K := biIndex 0 b) (𝟙 ⦋0⦌)
      (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0)
    have hu : rightModuleCells₂.map p.op (rightModuleCells₂.map s.op u) = u :=
      cell_eq_of_obj_eq rfl rfl
    rw [← hu]
    refine (ConcreteCategory.congr_hom (H.naturality p.op) _).trans ?_
    refine (congrArg ((B.map p.op).app (op ⦋1⦌)) (hHq₀ _)).trans ?_
    refine (NatTrans.naturality_apply (B.map p.op) (SimplexCategory.σ (0 : Fin 1)).op _).trans ?_
    refine congrArg ((B.obj (op (biIndex 0 b))).σ 0) ?_
    rw [hagree (op (biIndex 0 0)) (.inl rfl)]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (ν'.naturality p.op) (op ⦋0⦌)) _).symm
  refine ⟨ν', hagree, ⟨H, hH₁, hH₀, hobj⟩, hπ, fun w hw => ?_⟩
  rw [← hψ w hw]
  have hedge : EdgeHomotopy.arrowEdge ⟨H, hH₁, hH₀, hobj⟩ w = e w hw := by
    rw [EdgeHomotopy.arrowEdge, hHq₁ w hw, Equiv.symm_apply_apply, Category.assoc,
      nestedMap_unnestedMap, Category.comp_id]
  have key : ∀ {x y : X.Obj} {p q : (X.homSpace x y).Obj}
      (A C : Δ[1] ⟶ (X.homSpace x y).zeroSlice _⦋0⦌) (_ : A = C) a₀ a₁ c₀ c₁,
      hoCat.homOfPath (x := p) (y := q) A a₀ a₁ = hoCat.homOfPath C c₀ c₁ := by
    rintro x y p q A _ rfl _ _ _ _
    rfl
  exact key _ _ (hoPullback.lift_congr _ hedge rfl) _ _ _ _

omit hX hB hS hV in
/-- **Equal morphisms at a step give a class over it.** -/
theorem exists_cellClassesπ_eq_of_homMk_eq {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    (μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X)
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k) {a : ℕ}
    {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o) (hN : IsCompleteNFoldSegal N.space)
    (w : S.obj (op (biIndex a 1))) (hw : IsOver μ o w) {A T : N.space.Obj}
    (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
    (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)
    (e : hoCat.homMk (pairsChart μ μ' h N w hw A T hA hT).self =
      hoCat.homMk (pairsChart μ μ' h N w hw A T hA hT).other) :
    ∃ c, (cellClassesπ μ μ' h).app (op (biIndex a 1)) c = w := by
  have : SSet.KanComplex (pairsChart μ μ' h N w hw A T hA hT).space.core :=
    (isCompleteNFoldSegal_homSpace hN _ _).1.kanComplex_level _
  obtain ⟨E⟩ := nonempty_edge_of_π₀_mk_eq (pairsChart μ μ' h N w hw A T hA hT).space.core
    (π₀_mk_eq_of_homMk_eq hN e)
  exact ⟨_, (pairsChart μ μ' h N w hw A T hA hT).fillerClassesπ_toClass
    (SSet.π₀.mk (pathVertex (SSet.yonedaEquiv.symm E.edge) (intervalVertex_zero_comp_edge E)
      (intervalVertex_one_comp_edge E)))⟩

end HigherFusion
