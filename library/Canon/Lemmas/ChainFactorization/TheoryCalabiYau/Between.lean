/-
Discs of an open theory between intervals.
-/
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.Disc

/-!
# A disc between intervals

A disc between the intervals `α` and `β` is the disc beside `α` tensored with the identity of `β`,
between concatenations.  Hence two discs on disjoint intervals commute by the Koszul rule.

* `betweenHom`, `appendHom_betweenHom`: a disc between intervals.
* `act_act`: two discs commute up to the Koszul sign.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {α β : List (L × L)}

/-- A disc between the intervals `α` and `β`. -/
def betweenHom (g : Disc L) (α β : List (L × L)) :
    (openObject ((α ++ g.source) ++ β) : Open K d L) ⟶ openObject ((α ++ g.target) ++ β) :=
  permHom (IntervalPerm.swapLast α g.source β) ≫ discHom g (α ++ β) ≫
    permHom (IntervalPerm.swapLast α β g.target)

/-- A disc between intervals is a tensor product between concatenations. -/
theorem appendHom_betweenHom (g : Disc L) (α β : List (L × L)) :
    appendHom (α ++ g.source) β ≫ betweenHom g α β =
      tensorHom (discHom g α) (𝟙 (openObject β : Open K d L)) ≫ appendHom (α ++ g.target) β := by
  have hinv : ∀ δ ε : List (L × L),
      (permHom (IntervalPerm.swap δ ε) : (openObject (δ ++ ε) : Open K d L) ⟶ _) ≫
        permHom (IntervalPerm.swap ε δ) = 𝟙 _ := fun δ ε => by
    rw [permHom_comp, show (IntervalPerm.swap δ ε).trans (IntervalPerm.swap ε δ) =
      IntervalPerm.refl _ from IntervalPerm.ext_pos fun i => by
        have := i.2
        simp only [List.length_append] at this
        simp only [IntervalPerm.pos_trans, IntervalPerm.pos_refl, IntervalPerm.pos_swap]
        grind, permHom_refl]
  have hσ : (discHom g (β ++ α) : (openObject ((β ++ α) ++ g.source) : Open K d L) ⟶ _) =
      permHom ((IntervalPerm.swap β α).append (IntervalPerm.refl g.source)) ≫
        discHom g (α ++ β) ≫
          permHom ((IntervalPerm.swap α β).append (IntervalPerm.refl g.target)) := by
    rw [← Category.assoc, ← permHom_discHom, Category.assoc, permHom_comp,
      show ((IntervalPerm.swap β α).append (IntervalPerm.refl g.target)).trans
        ((IntervalPerm.swap α β).append (IntervalPerm.refl g.target)) = IntervalPerm.refl _ from
          IntervalPerm.ext_pos fun i => by
            have := i.2
            simp only [List.length_append] at this
            simp only [IntervalPerm.pos_trans, IntervalPerm.pos_refl, IntervalPerm.pos_append,
              IntervalPerm.pos_swap]
            grind, permHom_refl, Category.comp_id]
  refine Eq.symm ?_
  calc tensorHom (discHom g α) (𝟙 (openObject β : Open K d L)) ≫ appendHom (α ++ g.target) β
      = tensorHom (discHom g α) (𝟙 (openObject β : Open K d L)) ≫
          (appendHom (α ++ g.target) β ≫ permHom (IntervalPerm.swap (α ++ g.target) β)) ≫
            permHom (IntervalPerm.swap β (α ++ g.target)) := by
        rw [Category.assoc, hinv, Category.comp_id]
    _ = (braiding (openObject (α ++ g.source)) (openObject β)).hom ≫
          (tensorHom (𝟙 (openObject β : Open K d L)) (discHom g α) ≫
            appendHom β (α ++ g.target)) ≫ permHom (IntervalPerm.swap β (α ++ g.target)) := by
        rw [appendHom_swap]
        simp only [← Category.assoc]
        rw [braiding_naturality (discHom_mem g α) (id_mem _), mul_zero, Int.negOnePow_zero,
          one_smul]
    _ = appendHom (α ++ g.source) β ≫ betweenHom g α β := by
        rw [tensorHom_discHom]
        simp only [← Category.assoc]
        rw [← appendHom_swap, hσ]
        simp only [betweenHom, Category.assoc]
        congr 1
        simp only [permHom_comp, permHom_comp_assoc]
        congr 2
        · refine IntervalPerm.ext_pos fun i => ?_
          have := i.2
          simp only [List.length_append] at this
          simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
            IntervalPerm.pos_refl, IntervalPerm.pos_swap, IntervalPerm.pos_swapLast]
          grind
        · refine congrArg (permHom (K := K) (d := d)) (IntervalPerm.ext_pos fun i => ?_)
          have := i.2
          simp only [List.length_append] at this
          simp only [IntervalPerm.pos_trans, IntervalPerm.pos_ofEq, IntervalPerm.pos_append,
            IntervalPerm.pos_refl, IntervalPerm.pos_swap, IntervalPerm.pos_swapLast]
          grind

/-- Two discs on disjoint intervals commute by the Koszul rule. -/
theorem betweenHom_discHom (g h : Disc L) (α : List (L × L)) :
    betweenHom g α h.source ≫ discHom h (α ++ g.target) =
      (g.deg d * h.deg d).negOnePow • ((discHom h (α ++ g.source) :
        (openObject ((α ++ g.source) ++ h.source) : Open K d L) ⟶ _) ≫
          betweenHom g α h.target) := by
  refine eq_of_appendHom ?_
  rw [← Category.assoc, appendHom_betweenHom, Category.assoc, appendHom_discHom,
    ← Category.assoc, tensorHom_comp _ _ (discHom_mem g α) (discCell_mem h), Category.comp_id,
    Category.id_comp]
  simp only [Units.smul_def, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  rw [← Category.assoc (appendHom (α ++ g.source) h.source), appendHom_discHom, Category.assoc,
    appendHom_betweenHom, ← Category.assoc,
    tensorHom_comp _ _ (id_mem (openObject (α ++ g.source))) (id_mem (openObject h.target)),
    Category.comp_id, Category.id_comp, mul_zero, Int.negOnePow_zero, one_smul]

variable (M : LeftModule.{u, u, u, u} K (Open K d L))

/-- The action of a disc between intervals is that of `betweenHom`, with its weight. -/
theorem actBetween_apply (hM : IsHSplit M) (g : Disc L) (α β : List (L × L))
    (x : M.obj (openObject ((α ++ g.source) ++ β))) :
    (intervalFunctor M hM).actBetween (discMap M) g α β x =
      (g.weight : K) • M.act (betweenHom g α β) x := by
  simp only [IntervalFunctor.actBetween, LinearMap.comp_apply, discMap_apply, betweenHom,
    M.act_comp, map_smul]

/-- Two discs acting on separate intervals commute by the Koszul rule. -/
theorem act_act (hM : IsHSplit M) (g h : Disc L) (α : List (L × L))
    (x : M.obj (openObject ((α ++ g.source) ++ h.source))) :
    discMap M h (α ++ g.target) ((intervalFunctor M hM).actBetween (discMap M) g α h.source x) =
      (g.deg d * h.deg d).negOnePow •
        (intervalFunctor M hM).actBetween (discMap M) g α h.target
          (discMap M h (α ++ g.source) x) := by
  rw [actBetween_apply, actBetween_apply, discMap_apply, map_smul, ← M.act_comp,
    betweenHom_discHom, discMap_apply, map_smul (M.act (betweenHom g α h.target)), ← M.act_comp]
  simp only [Units.smul_def, map_zsmul, LinearMap.smul_apply]
  rw [smul_comm (h.weight : K), smul_comm (h.weight : K), smul_comm (g.weight : K)]

end ChainFactorization.TheoryCalabiYau
