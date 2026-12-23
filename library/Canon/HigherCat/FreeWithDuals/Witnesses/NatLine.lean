import Canon.HigherCat.Adjoints.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.NatLine

/-!
# The natural numbers have no duals in any presentation

The natural numbers under addition, as a monoidal category with identity morphisms only, deloop to a
complete 2-fold Segal space. The number one has no negative, and so no space with the same
completion has adjoints.

## Main results

* `HigherCat.NatLine.isCompleteNFoldSegal`
* `HigherCat.NatLine.not_hasAdjoints_of_isCompletion`
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat.NatLine

/-- Zero is the only natural number with a negative, so the space is complete. -/
theorem isCompleteNFoldSegal : IsCompleteNFoldSegal space := by
  refine ⟨isKMonoidal.1.1, isKMonoidal.1.2.1, fun i k => ?_⟩
  fin_cases i
  · have e : sliceFunctor (0 : Fin 2) (zeroAfter 0 k) ⋙
        Pi.eval (fun _ : Fin 2 => SimplexCategory) 0 = 𝟭 _ := by
      rw [sliceFunctor, Functor.pi'_eval]
      exact if_pos rfl
    change IsCompleteSegalSpace ((sliceFunctor (0 : Fin 2) (zeroAfter 0 k) ⋙
      Pi.eval (fun _ : Fin 2 => SimplexCategory) 0).op ⋙
        nerve (SingleObj (Multiplicative ℕ)) ⋙ discrete)
    rw [e]
    exact (isCompleteSegalSpace_nerve_comp_discrete_iff _).2 fun a b f hf =>
      ⟨rfl, (Nat.add_eq_zero_iff.1 (IsIso.hom_inv_id f :)).2⟩
  · exact isKMonoidal.1.2.2.1 1 le_rfl k

open NoAdjointGenerator in
/-- A space with the same completion as the delooped natural numbers does not have adjoints. -/
theorem not_hasAdjoints_of_isCompletion {A T Y : NUpleSimplicialSpace.{0} (1 + 1)} (i : space ⟶ A)
    (hi : ∀ K, IsWeakEquivalence (i.app K)) {c : A ⟶ Y} {d : T ⟶ Y} (hc : IsCompletion c)
    (hd : IsCompletion d) : ¬ HasAdjoints T := by
  let g := i ≫ c
  have hA : IsCompleteNFoldSegal A :=
    (isCompleteNFoldSegal_iff_of_levelwise i (fun K => isKMonoidal.1.2.1 K.unop)
      hc.1.kanComplex_level hi).1 isCompleteNFoldSegal
  have hg : ∀ K, IsWeakEquivalence (g.app K) := fun K =>
    (hi K).comp (hc.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal hA hc.2.1 K)
  have hY : IsKMonoidal 1 0 Y := by
    refine ⟨⟨hc.2.1.1, hc.2.1.2.1, fun i _ => hc.2.1.2.2 i, fun j hj =>
      (isKMonoidal.1.2.2.2 j hj).of_isWeakEquivalence_app g hg⟩, fun j hj i hi k => ?_⟩
    refine IsWeakEquivalence.of_comp_left (hg _) ?_
    rw [CartesianMonoidalCategory.comp_toUnit]
    exact isKMonoidal.2 j hj i hi k
  -- the components of the levels of `Y` are the natural numbers
  have : IsIso ((NUpleSimplicialSpace.components (1 + 1)).map g) := by
    have : ∀ K, IsIso (((NUpleSimplicialSpace.components (1 + 1)).map g).app K) := fun K =>
      isIso_componentsSSet_map (hg K)
    exact NatIso.isIso_of_isIso_app _
  have : IsIso ((NUpleSimplicialSpace.toComponents (1 + 1)).app space) :=
    NUpleSimplicialSpace.isIso_toComponents_app _ fun _ => isIso_toComponentsSSet_app_discrete _
  let p : Y ⟶ space := (NUpleSimplicialSpace.toComponents (1 + 1)).app Y ≫
    inv ((NUpleSimplicialSpace.components (1 + 1)).map g) ≫
      inv ((NUpleSimplicialSpace.toComponents (1 + 1)).app space)
  have hp : g ≫ p = 𝟙 space :=
    ((NUpleSimplicialSpace.toComponents (1 + 1)).naturality_assoc g _).trans (by simp)
  intro hT
  refine NatLine.not_hasAdjoints (𝟙 _) (fun _ => isWeakEquivalence_id _)
    (fun K => isKMonoidal.1.2.1 K.unop) (isDwyerKanEquivalence_id _) isKMonoidal fun j h₀ h₁ f => ?_
  obtain rfl : j = 1 := by omega
  let q : T.cells 1 ⟶ space.cells 1 := Functor.curry.map (Functor.whiskerLeft _
    (Functor.whiskerLeft _ (d ≫ p)))
  obtain ⟨t, rfl⟩ : ∃ t, ((q.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t = f := by
    obtain ⟨x, -⟩ := hd.2.2.1 (NUpleSimplicialSpace.objMap g (show space.Obj from
      (Functor.const _).obj (SingleObj.star _)))
    let f' := (((cellsIso space).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f
    obtain ⟨h, hh⟩ := exists_joined_map hd.2.2 hY x
      (cls ((((cells₂Map g).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f'))
    have hj := hh.map ((cells₂Map p).app (op ⦋1⦌))
    obtain ⟨e, he₀, he₁⟩ := hj
    let t := (((zeroSliceFunctor 0).map (toArrows T x x)).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((T.homSpace x x).objZero h)
    have ht : (((cells₂Map (g ≫ p)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f' =
        (((cells₂Map (d ≫ p)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t :=
      (π₀DiscreteEquiv _).symm.injective (he₀.symm.trans he₁)
    refine ⟨(((cellsIso T).inv.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) t, ?_⟩
    rw [hp] at ht
    refine (congrArg (fun z => z.app (op ⦋0⦌) t)
      ((d ≫ p).naturality (indexIso ⦋1⦌ ⦋0⦌).symm.op.inv)).trans ?_
    refine (congrArg ((space.map (indexIso ⦋1⦌ ⦋0⦌).symm.op.inv).app (op ⦋0⦌)) ht.symm).trans ?_
    exact congrArg (fun z => ((z.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f)
      (cellsIso space).hom_inv_id
  obtain ⟨⟨l, hl⟩, r, hr⟩ := hT 1 h₀ h₁ t
  exact ⟨⟨_, hl.map q⟩, _, hr.map q⟩

end HigherCat.NatLine
