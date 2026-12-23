import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate.WittNorm
import Canon.Lemmas.ComplementaryLemmas.InducedTuple.CyclicRotation
import Canon.Lemmas.ComplementaryLemmas.InducedTuple.Uniqueness

/-!
# Existence and uniqueness of the Frobenius of an `E∞`-ring with an action

## Main results

* `ComplementaryLemmas.InducedTuple.exists_normFrobenius`: an `E∞`-ring with an action of `C_p` has a norm
  and a Frobenius.
* `ComplementaryLemmas.InducedTuple.exists_homotopy_norm`: the norm is unique up to homotopy.
* `ComplementaryLemmas.InducedTuple.exists_homotopy_frobenius`: the Frobenius is unique up to homotopy.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits

noncomputable section

namespace ComplementaryLemmas.InducedTuple

section Composites

variable {C : SSet.{u}} [Quasicategory C]

/-- Two edges that fit together are the first and the last side of a triangle. -/
theorem exists_composite {e f : C _⦋1⦌} (h : C.δ 0 e = C.δ 1 f) :
    ∃ t : C _⦋2⦌, C.δ 2 t = e ∧ C.δ 0 t = f := by
  obtain ⟨t, ht, -⟩ := InfinityCat.exists_simplex_of_innerFibration (m := 0) (terminal.from C) 1
    (by decide) (by decide) ![f, f, e] (fun a b hab ha hb => by
      fin_cases a <;> fin_cases b <;> simp_all) ((terminal.from C).app _ (C.σ 0 f))
    (fun j hj => SSet.yonedaEquiv.symm.injective (terminalIsTerminal.hom_ext _ _))
  exact ⟨t, ht 2 (by decide), ht 0 (by decide)⟩

/-- Composites of an edge with homotopic edges are homotopic. -/
theorem exists_homotopy_composite {t t' K : C _⦋2⦌} (h : C.δ 2 t = C.δ 2 t')
    (h₂ : C.δ 2 K = C.δ 0 t) (h₁ : C.δ 1 K = C.δ 0 t') :
    ∃ L : C _⦋2⦌, C.δ 2 L = C.δ 1 t ∧ C.δ 1 L = C.δ 1 t' ∧ C.δ 0 L = C.δ 0 K := by
  have d (x : C _⦋3⦌) (i j : Fin 3) (h : i ≤ j) : C.δ i (C.δ j.succ x) = C.δ j (C.δ i.castSucc x) :=
    δ_comp_δ_apply h x
  obtain ⟨x, hx, -⟩ := InfinityCat.exists_simplex_of_innerFibration (m := 1) (terminal.from C) 1
    (by decide) (by decide) ![K, t, t', t] (fun a b hab ha hb => by
      fin_cases a <;> fin_cases b <;> first
        | exact absurd rfl ha
        | exact absurd rfl hb
        | exact absurd hab (by decide)
        | exact h₁.symm
        | exact h₂.symm
        | exact h) ((terminal.from C).app _ (C.σ 0 t))
    (fun j hj => SSet.yonedaEquiv.symm.injective (terminalIsTerminal.hom_ext _ _))
  refine ⟨C.δ 1 x, ?_, ?_, ?_⟩
  · exact (d x 1 2 (by decide)).symm.trans (congrArg (C.δ 1) (hx 3 (by decide)))
  · exact (d x 1 1 le_rfl).symm.trans (congrArg (C.δ 1) (hx 2 (by decide)))
  · exact (d x 0 0 le_rfl).trans (congrArg (C.δ 0) (hx 0 (by decide)))

end Composites

variable {O : SSet.{u}} {q : O ⟶ finPointedNerve.{u}} [(underlyingCategory q).Quasicategory]
  {p : ℕ} {H : LocalSystemHomology (nerve (SingleObj (FinPointed.cyclicGroup.{u} p)))
    (underlyingQCat q)} {T : PFoldTateConstruction q p H}
  {Δp : ((ihom (underlyingCategory q)).obj (underlyingCategory q)) _⦋1⦌}

/-- An `E∞`-ring with an action of the cyclic group has a norm and a Frobenius. -/
theorem exists_normFrobenius (hΔ : IsTateDiagonal T Δp)
    (A : nerve (SingleObj (FinPointed.cyclicGroup.{u} p)) ⟶
      (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u})) :
    ∃ F : NormFrobenius T Δp (underlying A), F.ring.algebra = A := by
  obtain ⟨norm, hnorm, h₀, h₁⟩ := exists_isEquivariantNorm T.power A T.stablySymmetricMonoidal.1.2
    (cyclicRotation_rotationTo ⟨p - 1, Nat.sub_lt T.prime.pos one_pos⟩)
  have hs : faceOf 1 (toSimplex norm) = (curry T.power.tensor).app _ (underlying A) := by
    rw [← diagramVertex_homOfVertex_eq ((curry T.power.tensor).app _ _), homOfVertex_curry_app,
      faceOf, δ_one_toSimplex, h₀]
    rfl
  have ht : faceOf 0 (toSimplex norm) = diagramVertex (A ≫ commAlgebraForget q) := by
    rw [faceOf, δ_zero_toSimplex, h₁]
    rfl
  obtain ⟨t, ht₂, ht₀⟩ := exists_composite (C := underlyingCategory q)
    (e := (evalAt _ (underlying A)).app _ Δp)
    (f := (homOfVertex (faceOf 0 T.can)).app _ (toSimplex norm)) (by
      refine (δ_naturality_apply (evalAt _ (underlying A)) 0 Δp).symm.trans ?_
      refine (congrArg _ hΔ.2.1).trans ((evalAt_app_diagramVertex T.functor _).trans ?_)
      refine Eq.trans ?_ (δ_naturality_apply (homOfVertex (faceOf 0 T.can)) 1 _)
      exact congrArg ((homOfVertex (faceOf 0 T.can)).app _) hs.symm)
  exact ⟨{
    isTateDiagonal := hΔ
    action := diagramVertex (A ≫ commAlgebraForget q)
    action_base := evalAt_app_diagramVertex _ _
    ring := ⟨A, (homOfVertex_diagramVertex_eq _).symm⟩
    norm := toSimplex norm
    norm_src := hs
    norm_tgt := ht
    isNorm := by
      rwa [toSimplex, Equiv.symm_apply_apply, uncurry_curry]
    composite := t
    composite_diagonal := ht₂
    composite_norm := ht₀ }, rfl⟩

variable {R : (underlyingCategory q) _⦋0⦌}

/-- The norm of an `E∞`-ring with an action of the cyclic group is unique up to homotopy. -/
theorem exists_homotopy_norm (F F' : NormFrobenius T Δp R)
    (h : F.ring.algebra = F'.ring.algebra) :
    ∃ K : ((ihom (nerve (SingleObj (FinPointed.cyclicGroup.{u} p)))).obj
      (underlyingCategory q)) _⦋2⦌, faceOf 2 K = F.norm ∧ faceOf 1 K = F'.norm ∧ faceOf 0 K =
        ((ihom (nerve (SingleObj (FinPointed.cyclicGroup.{u} p)))).obj
          (underlyingCategory q)).σ 0 F.action := by
  have hn := F'.isNorm
  rw [← h] at hn
  obtain ⟨K, h₂, h₁, h₀⟩ := exists_homotopy_of_isEquivariantNorm T.stablySymmetricMonoidal.1.2
    (cyclicRotation_rotationTo ⟨p - 1, Nat.sub_lt T.prime.pos one_pos⟩) F.isNorm hn
  have e (x : ((ihom (nerve (SingleObj (FinPointed.cyclicGroup.{u} p)))).obj
      (underlyingCategory q)) _⦋1⦌) : toSimplex (uncurry (SSet.yonedaEquiv.symm x)) = x := by
    rw [toSimplex, curry_uncurry, Equiv.apply_symm_apply]
  refine ⟨toSimplex K, ?_, ?_, ?_⟩
  · rw [faceOf, δ_toSimplex, h₂, e]
  · rw [faceOf, δ_toSimplex, h₁, e]
  · rw [← F.norm_tgt, faceOf, faceOf, δ_toSimplex, h₀, ← e F.norm, δ_zero_toSimplex, σ_toSimplex,
      whiskerLeft_fst_assoc, e]

/-- The Frobenius of an `E∞`-ring with an action of the cyclic group is unique up to homotopy. -/
theorem exists_homotopy_frobenius (F F' : NormFrobenius T Δp R)
    (h : F.ring.algebra = F'.ring.algebra) :
    ∃ K : (underlyingCategory q) _⦋2⦌, faceOf 2 K = F.frobenius ∧ faceOf 1 K = F'.frobenius ∧
      faceOf 0 K = (underlyingCategory q).σ 0 (faceOf 0 F.frobenius) := by
  obtain ⟨K, h₂, h₁, h₀⟩ := exists_homotopy_norm F F' h
  let g := homOfVertex (faceOf 0 T.can)
  obtain ⟨L, l₂, l₁, l₀⟩ := exists_homotopy_composite (C := underlyingCategory q)
    (t := F.composite) (t' := F'.composite) (K := g.app _ K)
    (F.composite_diagonal.trans F'.composite_diagonal.symm)
    ((δ_naturality_apply g 2 K).symm.trans ((congrArg _ h₂).trans F.composite_norm.symm))
    ((δ_naturality_apply g 1 K).symm.trans ((congrArg _ h₁).trans F'.composite_norm.symm))
  refine ⟨L, l₂, l₁, l₀.trans ?_⟩
  refine (δ_naturality_apply g 0 K).symm.trans ((congrArg _ h₀).trans ?_)
  refine (σ_naturality_apply g 0 F.action).trans (congrArg ((underlyingCategory q).σ 0) ?_)
  refine (congrArg _ F.norm_tgt).symm.trans ((δ_naturality_apply g 0 F.norm).trans ?_)
  refine (congrArg _ F.composite_norm).symm.trans ?_
  exact δ_comp_δ_self_apply (i := (0 : Fin 2)) F.composite

end ComplementaryLemmas.InducedTuple
