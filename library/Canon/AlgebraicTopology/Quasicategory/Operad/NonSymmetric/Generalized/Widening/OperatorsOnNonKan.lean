import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Generalized
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

universe u

namespace OperatorsOnNonKanWidening

open CategoryTheory Limits Simplicial Opposite SSet

/-- For a simplicial set `S` with a vertex `s`, every vertex `b` of `N(Δᵒᵖ)` lifts along
`operatorsOnSpace S`: over `b`, take the map `Δ^0 ×_{N(Δᵒᵖ)} V → S` that is constant at `s`. -/
theorem exists_operatorsOnSpace_lift (S : SSet.{u}) (s : S _⦋0⦌)
    (b : deltaOpNerve.{u} _⦋0⦌) : ∃ x, (operatorsOnSpace S).app _ x = b := by
  classical
  let q : (uliftFunctor.obj (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{u}) ⟶
      deltaOpNerve.{u} :=
    uliftFunctor.map (nerveMap (CategoryOfElements.π (forget SimplexCategory)).op)
  refine ⟨⟨(b, fun m f v => if deltaOpNerve.map f.op b = q.app m v then
      some (S.map (SimplexCategory.const m.unop ⦋0⦌ 0).op s) else none),
    fun m f v => by dsimp only [q]; split_ifs with h <;> simp [h],
    fun m m' θ f v s' hs => ?_⟩, rfl⟩
  dsimp only at hs ⊢
  split_ifs at hs with h
  obtain rfl := Option.some_inj.mp hs
  have h' : deltaOpNerve.map (θ.unop ≫ f).op b = q.app m' ((uliftFunctor.obj
      (nerve (forget SimplexCategory).Elementsᵒᵖ) : SSet.{u}).map θ v) := by
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply, h]
    exact (NatTrans.naturality_apply q θ v).symm
  rw [if_pos h']
  have hc : (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫ θ =
      (SimplexCategory.const m'.unop ⦋0⦌ 0).op := by
    apply Quiver.Hom.unop_inj
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [← hc, Functor.map_comp_apply]

/-- `Δ[1]` is not a Kan complex: the horn `Λ[2, 0]` with faces `0 → 1` and `0 → 0` has no
filler, since a filler would need an edge `1 → 0`. -/
theorem not_kanComplex_stdSimplex_one : ¬ SSet.KanComplex (Δ[1] : SSet.{u}) := by
  intro h
  rw [SSet.KanComplex.iff] at h
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ Δ[1]) := fun j _ =>
    if j = 1 then SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) else 𝟙 _
  have key : SSet.stdSimplex.δ (1 : Fin 2) ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) = SSet.stdSimplex.δ 1 ≫ 𝟙 Δ[1] := by
    rw [Category.comp_id]
    refine (SSet.stdSimplex.map_comp _ _).symm.trans (congrArg _ ?_)
    ext i
    fin_cases i
    rfl
  have hf : SSet.horn.IsCompatible f := by
    refine (SSet.horn.isCompatible_iff (n := 0) f).2 ?_
    intro j k hj hk hjk
    have e : j = 1 ∧ k = 2 := by revert j k; decide
    obtain ⟨rfl, rfl⟩ := e
    exact key
  obtain ⟨φ, hφ⟩ := h f hf
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.map_surjective φ
  have h1 : SimplexCategory.δ 1 ≫ g = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 1 (by decide)).trans rfl))
  have h2 : SimplexCategory.δ 2 ≫ g = 𝟙 _ :=
    SSet.stdSimplex.map_injective ((SSet.stdSimplex.map_comp _ _).trans
      ((hφ 2 (by decide)).trans (SSet.stdSimplex.map_id _).symm))
  have a : g.toOrderHom 1 = 1 := congrArg (fun h => h.toOrderHom 1) h2
  have b : g.toOrderHom 2 = 0 := congrArg (fun h => h.toOrderHom 1) h1
  have := g.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  rw [a, b] at this
  exact absurd this (by decide)

/-- The widening, at the instance `S = Δ[1]`: `operatorsOnSpace Δ[1]` is defined and every
vertex of `N(Δᵒᵖ)` lifts along it, while `Δ[1]` is not a Kan complex, so the printed standing
assumption that `S` is a space fails. -/
theorem operatorsOnSpace_stdSimplex_one_widening :
    (∀ b : deltaOpNerve.{u} _⦋0⦌,
      ∃ x, (operatorsOnSpace (Δ[1] : SSet.{u})).app _ x = b) ∧
      ¬ SSet.KanComplex (Δ[1] : SSet.{u}) :=
  ⟨exists_operatorsOnSpace_lift _ (SSet.stdSimplex.obj₀Equiv.symm 0),
    not_kanComplex_stdSimplex_one⟩

open SSet.modelCategoryQuillen HomotopicalAlgebra in
/-- The printed case: `Δ[0]` is a Kan complex (it is terminal), and every vertex of `N(Δᵒᵖ)`
lifts along `operatorsOnSpace Δ[0]`. -/
theorem operatorsOnSpace_stdSimplex_zero_printed :
    SSet.KanComplex (Δ[0] : SSet.{u}) ∧
      ∀ b : deltaOpNerve.{u} _⦋0⦌, ∃ x, (operatorsOnSpace (Δ[0] : SSet.{u})).app _ x = b := by
  refine ⟨?_, exists_operatorsOnSpace_lift _ (SSet.stdSimplex.obj₀Equiv.symm 0)⟩
  have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
  infer_instance

end OperatorsOnNonKanWidening
