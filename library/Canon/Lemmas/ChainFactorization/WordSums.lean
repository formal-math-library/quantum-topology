import Canon.Lemmas.ChainFactorization.CountingCentre
import Canon.Lemmas.ChainFactorization.WordValues
import Canon.Lemmas.InfinityCat.LocalObjects.UnderArrows

/-!
# Functors of a word of colours and an object, in the natural numbers under addition

Let `ι` be a functor from a category `W` to families of colours of left modules.  A functor of an
object of `W` and an object of `T` with values in families of natural numbers under addition is
determined by its values at the members and the indices, which add up along the morphisms.

## Main definitions and results

* `ChainFactorization.sumWordValue`, with `ChainFactorization.sumWordValue_edge`.
* `ChainFactorization.hom_ext_sumWordValue`: these values determine the functor.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet InfinityCat

noncomputable section

namespace ChainFactorization

/-- A double sum with one term. -/
theorem sum_sum_ite_eq {m n : ℕ} {P : Fin m → Fin n → Prop} [∀ k y, Decidable (P k y)] {i : Fin m}
    {x : Fin n} (hP : ∀ k y, P k y ↔ k = i ∧ y = x) (F : Fin m → Fin n → ℕ) :
    (∑ k, ∑ y, if P k y then F k y else 0) = F i x := by
  rw [Finset.sum_eq_single i, Finset.sum_eq_single x]
  · exact if_pos ((hP i x).2 ⟨rfl, rfl⟩)
  · exact fun y _ hy => if_neg fun h => hy ((hP i y).1 h).2
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun k _ hk => Finset.sum_eq_zero fun y _ => if_neg fun h => hk ((hP k y).1 h).1
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A double sum with one column. -/
theorem sum_sum_ite_column {m n : ℕ} {P : Fin m → Fin n → Prop} [∀ k y, Decidable (P k y)]
    {x : Fin n} (hP : ∀ k y, P k y ↔ y = x) (F : Fin m → Fin n → ℕ) :
    (∑ k, ∑ y, if P k y then F k y else 0) = ∑ k, F k x :=
  Finset.sum_congr rfl fun k _ => (Finset.sum_eq_single x (fun y _ hy => if_neg fun h =>
    hy ((hP k y).1 h)) fun h => absurd (Finset.mem_univ _) h).trans (if_pos ((hP k x).2 rfl))

/-- Families of one size with the same values are equal. -/
theorem eq_of_sumValue_eq {x y : (nerve (SumFam ℕ)) _⦋0⦌} {m : ℕ} (hx : (nerveEquiv x).card = m)
    (hy : (nerveEquiv y).card = m) (h : ∀ j : Fin m, sumValue x j = sumValue y j) : x = y := by
  obtain ⟨⟨n, u⟩, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨⟨n', v⟩, rfl⟩ := nerveEquiv.symm.surjective y
  obtain rfl : n = m := hx
  obtain rfl : n' = n := hy
  exact congrArg (fun u => nerveEquiv.symm (⟨_, u⟩ : SumFam ℕ)) (funext fun j =>
    (dif_pos j.2).symm.trans ((h j).trans (dif_pos j.2)))

/-- A member at the algebra colour counts nothing. -/
theorem markedCount_eq_zero {Y : ModuleFamily.{0}} (h : Y.points.2 = ∅) (c : Fin Y.card) :
    ModuleFamily.markedCount Y c = 0 := by
  unfold ModuleFamily.markedCount
  rw [h]
  simp

/-- The module colour counts once. -/
theorem countTensor_module (U : SumFam ℕ) : countTensor.obj (ModuleFamily.module.{0}, U) = U := by
  refine nerveEquiv.symm.injective (eq_of_sumValue_eq (m := U.card) (one_mul _) rfl fun j => ?_)
  have hj : (j : ℕ) < 1 * U.card := (one_mul U.card).symm ▸ j.2
  refine (dif_pos hj).trans (Eq.trans ?_ (dif_pos j.2).symm)
  have e : finProdFinEquiv.symm (⟨j, hj⟩ : Fin (1 * U.card)) = ((0 : Fin 1), j) :=
    (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [finProdFinEquiv]))
  change ModuleFamily.markedCount ModuleFamily.module.{0}
    (finProdFinEquiv.symm (⟨j, hj⟩ : Fin (1 * U.card))).1 *
      U.mem (finProdFinEquiv.symm (⟨j, hj⟩ : Fin (1 * U.card))).2 = U.mem j
  rw [e, ModuleFamily.markedCount_module]
  exact one_mul _

variable {W : Type} [Category.{0} W] {ι : W ⥤ ModuleFamily.{0}} {T : SSet.{0}} {π : T ⟶ NFin.{0}}

/-- The value of a functor at an object of `W` with a member and an object of `T` with an index. -/
def sumWordValue (G : nerve W ⊗ T ⟶ nerve (SumFam ℕ)) (w : W) (t : T _⦋0⦌) {m n : ℕ} (i : Fin m)
    (x : Fin n) : ℕ :=
  sumValue (G.app (op ⦋0⦌) (nerveEquiv.symm w, t)) (finProdFinEquiv (i, x))

variable {G G' : nerve W ⊗ T ⟶ nerve (SumFam ℕ)}
  (hG : G ≫ SumFam.proj ℕ = smashProj (nerveMap (ι ⋙ ModuleFamily.indexFunctor)) π)

include hG

open Classical in
/-- Along an edge the values add up to at most those of the target, and exactly to them where it is
coCartesian. -/
theorem sumWordValue_edge {w w' : W} (f : w ⟶ w') {t t' : T _⦋0⦌} (l : Edge t t') {a b : FinPtd.{0}}
    {ψ : a ⟶ b} (hl : π.app (op ⦋1⦌) l.edge = ComposableArrows.mk₁ ψ) (i' : Fin (ι.obj w').card)
    (x' : Fin b.card) :
    (∑ i, ∑ x, if (ι.map f).1.2 i = some i' ∧ ψ x = some x' then sumWordValue G w t i x else 0) ≤
      sumWordValue G w' t' i' x' ∧
    (IsCoCartesianEdge (SumFam.proj ℕ) (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f, l.edge)) →
      sumWordValue G w' t' i' x' = ∑ i, ∑ x, if (ι.map f).1.2 i = some i' ∧ ψ x = some x' then
        sumWordValue G w t i x else 0) := by
  let e : (nerve W ⊗ T) _⦋1⦌ := (ComposableArrows.mk₁ f, l.edge)
  have h1 : (nerve W ⊗ T).δ 1 e = (nerveEquiv.symm w, t) :=
    Prod.ext (ComposableArrows.ext₀ rfl) l.src_eq
  have h0 : (nerve W ⊗ T).δ 0 e = (nerveEquiv.symm w', t') :=
    Prod.ext (ComposableArrows.ext₀ rfl) l.tgt_eq
  have h := sumValue_edge G hG e _ (smashProj_app ι f hl) (finProdFinEquiv (i', x'))
  rw [h1, h0] at h
  have hs : SumFam.push (FinPtd.smash.{0}.map (((ι.map f).1.2, ψ) :
        (FinPtd.of.{0} (ι.obj w).card, a) ⟶ (FinPtd.of.{0} (ι.obj w').card, b)) :
          Fin _ → Option (Fin _))
      (fun z : Fin ((ι.obj w).card * a.card) => sumValue (G.app (op ⦋0⦌) (nerveEquiv.symm w, t)) z)
        (finProdFinEquiv (i', x')) =
      ∑ i, ∑ x, if (ι.map f).1.2 i = some i' ∧ ψ x = some x' then sumWordValue G w t
          i x else 0 := by
    unfold SumFam.push
    refine (finProdFinEquiv.sum_comp _).symm.trans ((Fintype.sum_prod_type _).trans ?_)
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ =>
      if_congr (smash_map_eq_some (ι.map f).1.2 ψ) rfl rfl
  exact ⟨hs.symm.trans_le h.1, fun hc => (h.2 hc).trans hs⟩

/-- Along an inert morphism the target has the values of the source. -/
theorem sumWordValue_eq {w w' : W} (f : w ⟶ w') (t : T _⦋0⦌)
    (hc : IsCoCartesianEdge (SumFam.proj ℕ)
      (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f, (Edge.id t).edge)))
    {i : Fin (ι.obj w).card} {i' : Fin (ι.obj w').card}
    (h : ∀ k, (ι.map f).1.2 k = some i' ↔ k = i)
    (x : Fin (nerveEquiv (π.app (op ⦋0⦌) t)).card) :
    sumWordValue G w' t i' x = sumWordValue G w t i x :=
  ((sumWordValue_edge hG f (Edge.id t) (altSliceUnder.app_edge_id _
    (nerveEquiv.symm_apply_apply _).symm) i' x).2 hc).trans
      (sum_sum_ite_eq (fun k _ => and_congr (h k) Option.some_inj) _)

/-- The values at the members of an object add up to at most that at one member. -/
theorem sum_sumWordValue_le {w w' : W} (f : w ⟶ w') (t : T _⦋0⦌) {i' : Fin (ι.obj w').card}
    (h : ∀ k, (ι.map f).1.2 k = some i') (x : Fin (nerveEquiv (π.app (op ⦋0⦌) t)).card) :
    ∑ k : Fin (ι.obj w).card, sumWordValue G w t k x ≤ sumWordValue G w' t i' x :=
  (sum_sum_ite_column (fun k _ => (and_iff_right (h k)).trans Option.some_inj) _).symm.trans_le
    (sumWordValue_edge hG f (Edge.id t) (altSliceUnder.app_edge_id _
      (nerveEquiv.symm_apply_apply _).symm) i' x).1

/-- The values determine a functor. -/
theorem hom_ext_sumWordValue
    (hG' : G' ≫ SumFam.proj ℕ = smashProj (nerveMap (ι ⋙ ModuleFamily.indexFunctor)) π)
    (h : ∀ (w : W) t (i : Fin (ι.obj w).card) (x : Fin (nerveEquiv (π.app (op ⦋0⦌) t)).card),
      sumWordValue G w t i x = sumWordValue G' w t i x) : G = G' := by
  refine NerveOver.hom_ext (SumFam.index ℕ) (hG.trans hG'.symm) ?_
  rintro ⟨w, t⟩
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective w
  have hc : ∀ {K : nerve W ⊗ T ⟶ nerve (SumFam ℕ)},
      K ≫ SumFam.proj ℕ = smashProj (nerveMap (ι ⋙ ModuleFamily.indexFunctor)) π →
        (nerveEquiv (K.app (op ⦋0⦌) (nerveEquiv.symm w, t))).card =
          (ι.obj w).card * (nerveEquiv (π.app (op ⦋0⦌) t)).card := fun h =>
    congrArg (fun φ : nerve W ⊗ T ⟶ NFin.{0} =>
      (nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm w, t))).card) h
  refine eq_of_sumValue_eq (hc hG) (hc hG') fun z => ?_
  obtain ⟨⟨i, x⟩, rfl⟩ := finProdFinEquiv.surjective z
  exact h w t i x

omit hG

/-- A product of a morphism of families and a coCartesian morphism is coCartesian. -/
theorem isCoCartesianEdge_countTensor {Y Y' : ModuleFamily.{0}} (f : Y ⟶ Y') {U U' : SumFam ℕ}
    (g : U ⟶ U') (h : IsCoCartesianEdge (SumFam.proj ℕ) (ComposableArrows.mk₁ g)) :
    IsCoCartesianEdge (SumFam.proj ℕ)
      (ComposableArrows.mk₁ (countTensor.map ((f, g) : (Y, U) ⟶ (Y', U')))) := by
  refine (SumFam.isCoCartesianEdge_iff _).2 fun (z : Fin (Y'.card * U'.card)) => ?_
  obtain ⟨⟨b, b'⟩, rfl⟩ := finProdFinEquiv.surjective z
  refine le_of_le_of_eq ?_ (push_smash f.1.2 g.1 _ _ b b').symm
  change ModuleFamily.markedCount Y' (finProdFinEquiv.symm (finProdFinEquiv (b, b'))).1 * _ ≤ _
  rw [Equiv.symm_apply_apply]
  exact Nat.mul_le_mul (le_of_eq (ModuleFamily.sum_markedCount f b).symm)
    ((SumFam.isCoCartesianEdge_iff g).1 h b')

end ChainFactorization
