import Canon.Lemmas.ComplementaryLemmas.DualFibration.Dual

/-!
# The opposite of a fibration is not its dual

The opposite of a coCartesian fibration is a Cartesian fibration over the opposite base, with the
opposite fibres.  So it is a dual only if the fibres are equivalent to their opposites.  This fails
for the chain `0 < 1 < 2 < ⋯`, which has a first element and no last one.

## Main results

* `ComplementaryLemmas.isCartesianFibration_op`: the opposite of a coCartesian fibration.
* `ComplementaryLemmas.not_isEquivalence_chain_op`: the chain is not equivalent to its opposite.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open MonoidalCategory CartesianMonoidalCategory
open Export (relativeNerve)

noncomputable section

namespace ComplementaryLemmas

/-- The opposite of a coCartesian fibration is a Cartesian fibration. -/
theorem isCartesianFibration_op {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCoCartesianFibration p) :
    SSet.IsCartesianFibration (opFunctor.map p) := by
  have := hp.1
  have := SSet.JoyalHorn.innerFibration_op (F := p)
  have h := isCartesianFibration_of_isCoCartesianFibration_op (hp.of_isPullback
    (.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩))
  refine ⟨h.1, fun y f hf => ?_⟩
  obtain ⟨a, ha, hp, hc⟩ := h.2 y f hf
  exact ⟨a, ha, hp, (isCartesianEdge_iff_isCoCartesianEdge_op a).2 hc⟩

/-- The chain `0 < 1 < 2 < ⋯`. -/
abbrev chain : SSet.{u} :=
  nerve (ULift.{u} ℕ)

/-- The element of the chain that a vertex is. -/
def chainValue (x : chain.{u} _⦋0⦌) : ℕ :=
  (x.obj 0).down

theorem chainValue_le (e : chain.{u} _⦋1⦌) :
    chainValue (chain.δ 1 e) ≤ chainValue (chain.δ 0 e) :=
  have h : e.obj 0 ≤ e.obj 1 := leOfHom (e.map (homOfLE (Fin.zero_le 1)))
  h

/-- The chain has a first element and no last one, so it is not equivalent to its opposite. -/
theorem not_isEquivalence_chain_op (f : chain.{u} ⟶ chain.{u}.op) : ¬ IsEquivalence f := by
  rintro ⟨-, -, g, ⟨H, hH₀, hH₁, hH⟩, -⟩
  -- the values of `f` do not increase
  let a (n : ℕ) : chain.{u} _⦋0⦌ := ComposableArrows.mk₀ (ULift.up n)
  let b (n : ℕ) : ℕ := chainValue (opObjEquiv (f.app _ (a n)))
  have hb {m n : ℕ} (h : m ≤ n) : b n ≤ b m := by
    let e : chain.{u} _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (show ULift.up m ≤ ULift.up n from h))
    have h₁ : chain.op.δ 1 (f.app _ e) = f.app _ (a m) :=
      (δ_naturality_apply f 1 e).symm.trans (congrArg (f.app _) (ComposableArrows.ext₀ rfl))
    have h₀ : chain.op.δ 0 (f.app _ e) = f.app _ (a n) :=
      (δ_naturality_apply f 0 e).symm.trans (congrArg (f.app _) (ComposableArrows.ext₀ rfl))
    rw [SSet.op_δ] at h₀ h₁
    exact (congrArg chainValue (congrArg opObjEquiv h₀)).ge.trans
      ((chainValue_le (opObjEquiv (f.app _ e))).trans
        (congrArg chainValue (congrArg opObjEquiv h₁)).le)
  -- they determine their argument
  have hg (n : ℕ) : chainValue ((f ≫ g).app _ (a n)) = n := by
    obtain ⟨i, -⟩ := hH (a n)
    have h := chainValue_le (SSet.yonedaEquiv (lift (SSet.const (a n)) (𝟙 Δ[1]) ≫ H))
    have h' := chainValue_le i.edge
    rw [i.src_eq, i.tgt_eq] at h'
    have := le_antisymm h h'
    rw [δ_one_component H (a n), δ_zero_component H (a n), hH₀, hH₁] at this
    exact this.symm
  have hi : Function.Injective b := fun m n h => by
    have h' : f.app _ (a m) = f.app _ (a n) :=
      opObjEquiv.injective (ComposableArrows.ext₀ (ULift.ext _ _ h))
    rw [← hg m, ← hg n, NatTrans.comp_app_apply, NatTrans.comp_app_apply, h']
  have hs (n : ℕ) : b (n + 1) < b n := (hb n.le_succ).lt_of_ne fun e => n.succ_ne_self (hi e)
  exact not_strictAnti_of_wellFoundedLT b (strictAnti_nat_of_succ_lt hs)

/-- The coCartesian fibration over `Δᵒᵖ` whose fibres are all the chain. -/
abbrev chainFibration :
    relativeNerve ((Functor.const (AsSmall.{u} SimplexCategoryᵒᵖ)).obj chain.{u}) ⟶
      deltaOpNerve.{u} :=
  relativeNerve.proj _ ≫ deltaOpNerveOfAsSmall

theorem isCoCartesianFibration_chainFibration : IsCoCartesianFibration chainFibration.{u} :=
  Monadicity.isCoCartesianFibration_proj_comp (fun _ => inferInstanceAs (Quasicategory (nerve _)))
    deltaOpNerveOfAsSmall

theorem isCocartesianFibration_chainFibration :
    SSet.IsCocartesianFibration chainFibration.{u} := by
  refine ⟨isCoCartesianFibration_chainFibration.1.1, fun x f hf => ?_⟩
  obtain ⟨a, ha, hp, hc⟩ := isCoCartesianFibration_chainFibration.2 x f hf
  exact ⟨a, ha, hp, (FoundationalLemmas.LocalizationFibre.isCocartesianEdge_iff _ a).2 hc⟩

/-- The fibres of the opposite of `chainFibration` are not those of `chainFibration`. -/
theorem not_isEquivalence_fibre_op (i : AsSmall.{u} SimplexCategoryᵒᵖ)
    (f : (fibre chainFibration.{u} (deltaOpNerveOfAsSmall.{u}.app _ (Monadicity.objVertex i)) :
      SSet.{u}) ⟶ (fibre (opFunctor.map chainFibration.{u})
        (opObjEquiv.symm (deltaOpNerveOfAsSmall.{u}.app _ (Monadicity.objVertex i))) : SSet.{u})) :
    ¬ IsEquivalence f := fun hf =>
  have j := Monadicity.fibreValueIso ((Functor.const _).obj chain.{u}) deltaOpNerveOfAsSmall i
  have : Quasicategory (((Functor.const (AsSmall.{u} SimplexCategoryᵒᵖ)).obj chain.{u}).obj i) :=
    inferInstanceAs (Quasicategory chain.{u})
  have := hf.2.1
  have := hf.1
  have : Quasicategory ((fibre chainFibration.{u} (deltaOpNerveOfAsSmall.{u}.app _
      (Monadicity.objVertex i)) : SSet.{u}).op) := SSet.JoyalHorn.quasicategory_op
  not_isEquivalence_chain_op (j.hom ≫ f ≫ (fibreOpIso _ _).inv ≫ opFunctor.map j.inv)
    ((isEquivalence_of_isIso j.hom).comp (hf.comp
      ((isEquivalence_of_isIso (fibreOpIso _ _).inv).comp
        (isEquivalence_of_isIso (opFunctor.map j.inv)))))

end ComplementaryLemmas
