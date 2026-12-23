import Canon.Lemmas.FiniteTypeFoundations.Diagrams.PairingStruts

/-!
# Gluing against a strut between two glued colours

When circles count zero, gluing a product with a strut whose ends both have glued colours moves
one leg of the other factor to the colour of one end, weighted by its colour and that of the
other end: the strut cannot be glued to itself.

## Main results

* `DiagramSpace.wick_mul_strut_inr`: the rule.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.Diagram Jacobi.GaussianParts

namespace DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C S : Type}

/-- A strut glued to itself closes a circle. -/
theorem glueLoops_sum_strutsGraph_ne_zero {V L : Type} [DecidableEq V] [Finite V] [Fintype L]
    [DecidableEq L] (G : Diagram V L) {m : L ⊕ (Unit ⊕ Unit) → L ⊕ (Unit ⊕ Unit)}
    (hm : ∀ l, m (m l) = l) (he : m (Sum.inr (Sum.inl ())) = Sum.inr (Sum.inr ())) :
    (G.sum (strutsGraph Unit)).glueLoops m ≠ 0 := by
  classical
  have he' : m (Sum.inr (Sum.inr ())) = Sum.inr (Sum.inl ()) := by rw [← he, hm]
  set z : HalfEdge (V ⊕ Fin 0) (L ⊕ (Unit ⊕ Unit)) := Sum.inr (Sum.inr (Sum.inl ())) with hz
  have hends : ∀ y, (G.sum (strutsGraph Unit)).Reach m z y →
      y = z ∨ y = Sum.inr (Sum.inr (Sum.inr ())) := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | rfl <;> rcases hbc with rfl | rfl
      · exact Or.inr (sum_pair_inr G (strutsGraph Unit) (Sum.inr (Sum.inl ())))
      · exact Or.inr (congrArg Sum.inr he)
      · exact Or.inl (sum_pair_inr G (strutsGraph Unit) (Sum.inr (Sum.inr ())))
      · exact Or.inl (congrArg Sum.inr he')
  have hcirc : OnCircle (G.sum (strutsGraph Unit)) m z := by
    intro y hy hfix
    rcases hends y hy with rfl | rfl
    · rw [hz, legMap_inr, he] at hfix
      simp at hfix
    · rw [legMap_inr, he'] at hfix
      simp at hfix
  rw [glueLoops_eq_ncard_loopClasses hm]
  exact Set.ncard_ne_zero_of_mem ⟨z, hcirc, rfl⟩ (Set.toFinite _)

/-- A strut whose second end may only be glued to its first is lost. -/
theorem keepLeft_glueExp_mul_strut_eq_zero (W : Sym2 (C ⊕ Option S) → k) (a : S)
    (hW : ∀ c, W s(Sum.inr (some a), Sum.map id some c) = 0) (y : DiagramSpace k (C ⊕ S)) :
    keepLeft k (glueExp 0 W (recolour k (Sum.map id some) y *
      strut k (Sum.inr (some a)) (Sum.inr none))) = 0 := by
  classical
  refine LinearMap.congr_fun
    (f := (keepLeft k).toLinearMap.comp ((glueExp 0 W).comp
      (((mulHom k (C ⊕ Option S)).flip (strut k (Sum.inr (some a)) (Sum.inr none))).comp
        (recolour k (Sum.map id some)).toLinearMap))) (g := 0)
    (hom_ext fun n L _ _ G col => ?_) y
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.flip_apply, recolour_of,
    LinearMap.zero_apply]
  change keepLeft k (glueExp 0 W (of k G _ * _)) = 0
  rw [strut_eq, of_mul_of, glueExp_of, glueExpAt_apply, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [map_smul]
  by_cases h1 : m.1 (Sum.inr (Sum.inl ())) = Sum.inr (Sum.inl ())
  · rw [keepLeft_ofSpace_inr _ (l := ⟨Sum.inr (Sum.inl ()), h1⟩) (s := some a) rfl, smul_zero]
  by_cases h2 : m.1 (Sum.inr (Sum.inl ())) = Sum.inr (Sum.inr ())
  · rw [Space.contract_cls, zero_pow (glueLoops_sum_strutsGraph_ne_zero G m.2 h2), zero_smul,
      map_zero, map_zero, smul_zero]
  · obtain ⟨l, hl⟩ : ∃ l, m.1 (Sum.inr (Sum.inl ())) = Sum.inl l := by
      rcases h : m.1 (Sum.inr (Sum.inl ())) with l | ⟨⟩ | ⟨⟩
      · exact ⟨l, rfl⟩
      · exact absurd h h1
      · exact absurd h h2
    rw [pairWeight, Finset.prod_eq_zero (mk_mem_movedPairs h1) (by
      rw [hl, Sym2.map_mk]; exact hW (col l)), zero_smul]

/-- **Gluing against a strut between glued colours** moves one leg to one of its colours. -/
theorem wick_mul_strut_inr (w : Sym2 S → k) (a b : S) (x : DiagramSpace k (C ⊕ S)) :
    wick 0 w (x * strut k (Sum.inr a) (Sum.inr b)) =
      wick 0 w (legMoveHom (fun j => rightWeight w s(Sum.inr a, j)) (Sum.inr b) x) := by
  classical
  set f : Option S → S := fun o => o.getD b with hf
  set w' : Sym2 (Option S) → k := fun z => w (z.map f) with hw'
  set w₁ : Sym2 (Option S) → k := fun z => if none ∈ z then 0 else w' z with hw₁
  set W₁ : Sym2 (C ⊕ Option S) → k := rightWeight w₁ with hW₁
  set W₂ : Sym2 (C ⊕ Option S) → k := rightWeight w' - W₁ with hW₂
  set u : C ⊕ S → C ⊕ Option S := Sum.map id some with hu
  set e : DiagramSpace k (C ⊕ Option S) := strut k (Sum.inr (some a)) (Sum.inr none) with he
  have hback : ∀ y, recolour k (Sum.map id f) (recolour k u y) = y := fun y => by
    rw [recolour_recolour_apply, show Sum.map id f ∘ u = id by
      funext c; rcases c with c | s <;> rfl, recolour_id_apply]
  have hpull : (fun z : Sym2 (C ⊕ S) => W₁ (z.map u)) = rightWeight w := by
    funext z
    induction z using Sym2.ind with
    | _ p q => rcases p with p | p <;> rcases q with q | q <;> simp [hW₁, hw₁, hw', hu, hf]
  have hnone : ∀ c, W₁ s(Sum.inr none, c) = 0 := by
    rintro (c | o) <;> simp [hW₁, hw₁]
  have hone : ∀ c, W₂ s(Sum.inr (some a), u c) = 0 := by
    rintro (c | s) <;> simp [hW₂, hW₁, hw₁, hu]
  have hstage : ∀ y, wick 0 w' y = keepLeft k (glueExp 0 W₂ (glueExp 0 W₁ y)) := fun y => by
    rw [glueExp_glueExp, hW₂, add_sub_cancel, wick_apply]
  have h1 : x * strut k (Sum.inr a) (Sum.inr b) =
      recolour k (Sum.map id f) (recolour k u x * e) := by
    rw [map_mul, hback, he, recolour_strut]
    rfl
  rw [h1, wick_recolour_right, hstage, glueExp_mul_strut 0 W₁ _ _ hnone, map_add (glueExp 0 W₂),
    map_add (keepLeft k), glueExp_recolour, hpull, keepLeft_glueExp_mul_strut_eq_zero W₂ a hone,
    zero_add, ← hstage, ← wick_recolour_right, legMove_apply]
  refine congrArg (wick 0 w) (LinearMap.congr_fun
    (f := (recolour k (Sum.map id f)).toLinearMap.comp
      ((legMoveHom (fun j => W₁ s(Sum.inr (some a), j)) (Sum.inr none)).comp
        (recolour k u).toLinearMap))
    (g := legMoveHom (fun j => rightWeight w s(Sum.inr a, j)) (Sum.inr b))
    (hom_ext fun n L _ _ G col => ?_) x)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, recolour_of, legMoveHom_of, map_sum,
    map_smul]
  refine Finset.sum_congr rfl fun l _ => congrArg₂ (· • ·) ?_ (congrArg (of k G) ?_)
  · exact congrFun hpull s(Sum.inr a, col l)
  · funext z
    by_cases hz : z = l
    · subst hz
      simp [hf]
    · rcases hc : col z with c | s <;> simp [hu, hz, hc, hf]

end DiagramSpace

end FiniteTypeFoundations

end
