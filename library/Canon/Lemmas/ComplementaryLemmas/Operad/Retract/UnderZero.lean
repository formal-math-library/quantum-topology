import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal
import Canon.Lemmas.ComplementaryLemmas.Operad.LeftConeSimplex
import Canon.Lemmas.ComplementaryLemmas.Operad.Retract

/-!
# Objects under a zero object

In the nerve of the category with objects `0` and `X` every simplex extends in exactly one way to a
simplex with `0` as first vertex. So the slice under `0` is the whole nerve.

## Main result

* `ComplementaryLemmas.Retract.isIso_underSlice_proj`: the projection from the slice is an isomorphism.
-/

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace ComplementaryLemmas.Retract

open AugmentedSimplexCategory (tensorObjOf inl' inr')

/-- A simplex preceded by the zero object. -/
def zeroCons {n : SimplexCategory} (t : (nerve Obj).obj (op n)) :
    (nerve Obj).obj (op (tensorObjOf ⦋0⦌ n)) :=
  let c : Fin ((tensorObjOf ⦋0⦌ n).len + 1) ⥤ Fin (n.len + 1) :=
    Monotone.functor (f := fun k => ⟨k.1 - 1, by have := k.2; simp at this; omega⟩)
      fun k l h => Nat.sub_le_sub_right h 1
  functorOf (J := Fin ((tensorObjOf ⦋0⦌ n).len + 1))
    (fun {k _} φ => !decide (k.1 = 0) && (t.map (c.map φ)).1) fun {k l m} φ ψ => by
      have h : k.1 ≤ l.1 := leOfHom φ
      rw [c.map_comp, t.map_comp]
      change (_ && ((t.map (c.map φ)).1 && (t.map (c.map ψ)).1)) = _
      by_cases hk : k.1 = 0
      · simp [hk]
      · have hl : l.1 ≠ 0 := by omega
        simp [hk, hl]

/-- The first summand of an ordinal sum with one point is the first vertex. -/
theorem inl'_apply (n : SimplexCategory) (k : Fin 1) :
    ((inl' ⦋0⦌ n).toOrderHom k).1 = 0 := by
  rw [AugmentedSimplexCategory.inl'_eval]
  simp

/-- The second summand of an ordinal sum with one point is moved up by one. -/
theorem inr'_apply (n : SimplexCategory) (k : Fin (n.len + 1)) :
    ((inr' ⦋0⦌ n).toOrderHom k).1 = k.1 + 1 := by
  rw [AugmentedSimplexCategory.inr'_eval]
  simp [Nat.add_comm]

/-- The value of a map of a chain depends only on its ends. -/
theorem value_eq_of_eq {n : ℕ} (t : Fin (n + 1) ⥤ Obj) {i j i' j' : Fin (n + 1)} (φ : i ⟶ j)
    (φ' : i' ⟶ j') (hi : i.1 = i'.1) (hj : j.1 = j'.1) : (t.map φ).1 = (t.map φ').1 := by
  obtain rfl := Fin.ext hi
  obtain rfl := Fin.ext hj
  exact congrArg (fun ψ => (t.map ψ).1) (Subsingleton.elim φ φ')

/-- A simplex extends in exactly one way to a simplex with the zero object as first vertex. -/
theorem existsUnique_zeroCons {n : SimplexCategory} (t : (nerve Obj).obj (op n)) :
    ∃! s : (nerve Obj).obj (op (tensorObjOf ⦋0⦌ n)),
      (nerve Obj).map (inl' ⦋0⦌ n).op s = nerveEquiv.symm ⟨false⟩ ∧
        (nerve Obj).map (inr' ⦋0⦌ n).op s = t := by
  refine ⟨zeroCons t, ⟨?_, ?_⟩, ?_⟩
  · refine functor_ext fun {i j} φ => ?_
    change (!decide (((inl' ⦋0⦌ n).toOrderHom i).1 = 0) && _) = false
    rw [inl'_apply]
    rfl
  · refine functor_ext fun {i j} φ => ?_
    change (!decide (((inr' ⦋0⦌ n).toOrderHom i).1 = 0) && _) = _
    rw [inr'_apply]
    have h (k : Fin (n.len + 1)) : ((inr' ⦋0⦌ n).toOrderHom k).1 - 1 = k.1 := by
      rw [inr'_apply, Nat.add_sub_cancel]
    exact (Bool.true_and _).trans (value_eq_of_eq t _ _ (h i) (h j))
  · rintro s ⟨h₀, h₁⟩
    refine functor_ext fun {i j} φ => ?_
    change (s.map φ).1 = (!decide (i.1 = 0) && _)
    by_cases hi : i.1 = 0
    · have h : (s.obj i).nonzero = false := by
        have h' := congrArg (fun r : ComposableArrows Obj 0 => (r.obj 0).nonzero) h₀
        have e : (inl' ⦋0⦌ n).toOrderHom 0 = i := Fin.ext ((inl'_apply n 0).trans hi.symm)
        rw [← e]
        exact h'
      rw [decide_eq_true hi]
      exact Bool.eq_false_iff.2 fun hs => Bool.false_ne_true (h.symm.trans ((s.map φ).2 hs).1)
    · subst h₁
      rw [decide_eq_false hi]
      refine Eq.trans ?_ (Bool.true_and _).symm
      have h (k : Fin ((tensorObjOf ⦋0⦌ n).len + 1)) (hk : i.1 ≤ k.1)
          (hk' : k.1 - 1 < n.len + 1) :
          k.1 = ((inr' ⦋0⦌ n).toOrderHom ⟨k.1 - 1, hk'⟩).1 := by
        rw [inr'_apply]
        exact (Nat.succ_pred (by omega)).symm
      exact value_eq_of_eq (n := (tensorObjOf ⦋0⦌ n).len) s φ _ (h i le_rfl _)
        (h j (leOfHom φ) _)

/-- A simplex of a copy of the nerve extends in exactly one way to the cone on it with the zero
object at the cone point. -/
theorem existsUnique_cone {n : SimplexCategory} {L : SSet.{0}}
    (e : SSet.stdSimplex.obj (tensorObjOf ⦋0⦌ n) ≅ L) {p : Δ[0] ⟶ L}
    {q : SSet.stdSimplex.obj n ⟶ L} (hp : SSet.stdSimplex.map (inl' ⦋0⦌ n) ≫ e.hom = p)
    (hq : SSet.stdSimplex.map (inr' ⦋0⦌ n) ≫ e.hom = q) {B : SSet.{0}} (i : B ⟶ nerve Obj)
    [IsIso i] (x : B _⦋0⦌) (hx : i.app _ x = nerveEquiv.symm ⟨false⟩) (t : B.obj (op n)) :
    ∃! f : L ⟶ B, p ≫ f = SSet.const x ∧ SSet.yonedaEquiv (q ≫ f) = t := by
  subst hp hq
  have key (f : L ⟶ B) : ((SSet.stdSimplex.map (inl' ⦋0⦌ n) ≫ e.hom) ≫ f = SSet.const x ∧
      SSet.yonedaEquiv ((SSet.stdSimplex.map (inr' ⦋0⦌ n) ≫ e.hom) ≫ f) = t) ↔
        ((nerve Obj).map (inl' ⦋0⦌ n).op (SSet.yonedaEquiv (e.hom ≫ f ≫ i)) =
          nerveEquiv.symm ⟨false⟩ ∧
        (nerve Obj).map (inr' ⦋0⦌ n).op (SSet.yonedaEquiv (e.hom ≫ f ≫ i)) = i.app _ t) := by
    have hi (m : SimplexCategoryᵒᵖ) : Function.Injective (i.app m) :=
      ((isIso_iff_bijective (i.app m)).1 inferInstance).1
    have hm {m : SimplexCategory} (g : m ⟶ tensorObjOf ⦋0⦌ n) :
        (nerve Obj).map g.op (SSet.yonedaEquiv (e.hom ≫ f ≫ i)) =
          i.app _ (SSet.yonedaEquiv ((SSet.stdSimplex.map g ≫ e.hom) ≫ f)) := by
      rw [SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_comp]
      simp only [Category.assoc]
    rw [hm, hm, ← hx, (hi _).eq_iff, (hi _).eq_iff, ← SSet.yonedaEquiv.injective.eq_iff,
      SSet.yonedaEquiv_const]
  obtain ⟨s, hs, hu⟩ := existsUnique_zeroCons (i.app _ t)
  refine ⟨e.inv ≫ SSet.yonedaEquiv.symm s ≫ inv i, (key _).2 ?_, fun f hf => ?_⟩
  · simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc,
      Equiv.apply_symm_apply] using hs
  · rw [← hu _ ((key f).1 hf)]
    simp only [Equiv.symm_apply_apply, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc]

/-- The projection from the objects under the zero object is an isomorphism. -/
theorem isIso_underSlice_proj {B : SSet.{0}} (i : B ⟶ nerve Obj) [IsIso i] (x : B _⦋0⦌)
    (hx : i.app _ x = nerveEquiv.symm ⟨false⟩) : IsIso (underSlice.proj x) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((underSlice.proj x).app n) := by
    rw [isIso_iff_bijective]
    obtain ⟨e, he₀, he₁⟩ := ConeSimplex.exists_iso_leftCone_stdSimplex.{0} n.unop
    have h := existsUnique_cone e he₀ he₁ i x hx
    refine ⟨fun f g hfg => Subtype.ext ((h _).unique ⟨f.2, rfl⟩ ⟨g.2, hfg.symm⟩), fun t => ?_⟩
    obtain ⟨f, hf, -⟩ := h t
    exact ⟨⟨f, hf.1⟩, hf.2⟩
  exact NatIso.isIso_of_isIso_app _

end ComplementaryLemmas.Retract
