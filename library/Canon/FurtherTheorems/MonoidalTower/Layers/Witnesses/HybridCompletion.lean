import Canon.HigherCat.DwyerKan.Witnesses.CompletionUnique
import Canon.FurtherTheorems.MonoidalTower.Layers

/-!
# Hybrid completions, one value of the first indices at a time

At all values of its first `k` indices a `k`-hybrid space is a complete fold Segal space in the
others.  So what is known of completions holds for hybrid ones: a map between two of them that
commutes with the maps from the completed space is a weak homotopy equivalence at every level.

## Main statements

* `FurtherTheorems.MonoidalTower.isCompleteNFoldSegal_prependFunctor`
* `FurtherTheorems.MonoidalTower.IsHybridCompletion.isWeakEquivalence_app_of_comp_eq`
-/

universe u

open CategoryTheory Opposite HigherCat

namespace FurtherTheorems.MonoidalTower

variable {d k : ℕ}

/-! ### Multi-indices with given first entries -/

/-- The first `k` entries are the given ones. -/
theorem prependFunctor_eval_of_lt (l : Fin k → SimplexCategory) {i : Fin (d + k)}
    (h : (i : ℕ) < k) : prependFunctor (d := d) l ⋙ Pi.eval (fun _ => SimplexCategory) i =
      (Functor.const _).obj (l ⟨i, h⟩) :=
  (Functor.pi'_eval _ i).trans (dif_pos h)

/-- The other entries are those of the multi-index. -/
theorem prependFunctor_eval_addNat (l : Fin k → SimplexCategory) (i : Fin d) :
    prependFunctor (d := d) l ⋙ Pi.eval (fun _ => SimplexCategory) (i.addNat k) =
      Pi.eval (fun _ => SimplexCategory) i := by
  have h : ¬((i.addNat k : Fin (d + k)) : ℕ) < k := by simp
  refine (Functor.pi'_eval _ _).trans ((dif_neg h).trans ?_)
  congr 1
  exact Fin.ext (by simp)

/-- The first `k` entries are the given ones. -/
theorem prependFunctor_obj_of_lt (l : Fin k → SimplexCategory) (K : Fin d → SimplexCategory)
    {i : Fin (d + k)} (h : (i : ℕ) < k) : (prependFunctor l).obj K i = l ⟨i, h⟩ :=
  Functor.congr_obj (prependFunctor_eval_of_lt l h) K

/-- The other entries are those of the multi-index. -/
theorem prependFunctor_obj_addNat (l : Fin k → SimplexCategory) (K : Fin d → SimplexCategory)
    (i : Fin d) : (prependFunctor l).obj K (i.addNat k) = K i :=
  Functor.congr_obj (prependFunctor_eval_addNat l i) K

/-- A place is one of the first `k` or one of the others. -/
theorem lt_or_exists_addNat (j : Fin (d + k)) : (j : ℕ) < k ∨ ∃ a : Fin d, j = a.addNat k :=
  (Nat.lt_or_ge j k).imp_right fun h => ⟨j.subNat k h, (Fin.addNat_subNat h).symm⟩

/-- Every multi-index consists of its first `k` entries and the others. -/
theorem exists_eq_prependFunctor_obj (K : (Fin (d + k) → SimplexCategory)ᵒᵖ) :
    ∃ (l : Fin k → SimplexCategory) (M : Fin d → SimplexCategory),
      K = op ((prependFunctor l).obj M) := by
  refine ⟨fun i => K.unop ⟨i, by omega⟩, fun i => K.unop (i.addNat k), congrArg op ?_⟩
  funext j
  obtain h | ⟨a, rfl⟩ := lt_or_exists_addNat j
  · rw [prependFunctor_obj_of_lt _ _ h]
  · rw [prependFunctor_obj_addNat]

/-- Inserting a simplex at one of the other places commutes with prepending the first entries. -/
theorem sliceFunctor_comp_prependFunctor (l : Fin k → SimplexCategory) (i : Fin d)
    (K : Fin d → SimplexCategory) : sliceFunctor i K ⋙ prependFunctor l =
      sliceFunctor (i.addNat k) ((prependFunctor l).obj K) := by
  refine Functor.pi_ext _ _ fun j => ?_
  rw [Functor.assoc, sliceFunctor, sliceFunctor, Functor.pi'_eval]
  obtain h | ⟨a, rfl⟩ := lt_or_exists_addNat j
  · rw [prependFunctor_eval_of_lt l h, prependFunctor_obj_of_lt l K h, if_neg]
    · rfl
    · rintro rfl
      simp at h
  · rw [prependFunctor_eval_addNat, Functor.pi'_eval, prependFunctor_obj_addNat]
    exact if_congr (Fin.addNat_inj k).symm rfl rfl

/-- Freezing the entries up to one of the other places commutes with prepending the first
entries. -/
theorem freezeFunctor_comp_prependFunctor (l : Fin k → SimplexCategory) (i : Fin d)
    (K : Fin d → SimplexCategory) : freezeFunctor i K ⋙ prependFunctor l =
      prependFunctor l ⋙ freezeFunctor (i.addNat k) ((prependFunctor l).obj K) := by
  refine Functor.pi_ext _ _ fun j => ?_
  rw [Functor.assoc, Functor.assoc, freezeFunctor, freezeFunctor, Functor.pi'_eval]
  obtain h | ⟨a, rfl⟩ := lt_or_exists_addNat j
  · have hj : j < i.addNat k := Fin.lt_def.2 (h.trans_le (by simp))
    rw [prependFunctor_eval_of_lt l h, prependFunctor_obj_of_lt l K h, if_pos hj]
    rfl
  · rw [prependFunctor_eval_addNat, Functor.pi'_eval, prependFunctor_obj_addNat]
    simp only [Fin.addNat_inj, Fin.lt_def, Fin.val_addNat, Nat.add_lt_add_iff_right]
    split_ifs
    · rfl
    · rfl
    · exact (prependFunctor_eval_addNat l a).symm

/-- Putting zeros after one of the other places commutes with prepending the first entries. -/
theorem prependFunctor_zeroAfter (l : Fin k → SimplexCategory) (i : Fin d)
    (K : Fin d → SimplexCategory) : (prependFunctor l).obj (zeroAfter i K) =
      zeroAfter (i.addNat k) ((prependFunctor l).obj K) := by
  funext j
  obtain h | ⟨a, rfl⟩ := lt_or_exists_addNat j
  · have hj : ¬i.addNat k < j := fun hj => absurd (Fin.lt_def.1 hj) (by simp; omega)
    rw [prependFunctor_obj_of_lt l _ h, zeroAfter, if_neg hj, prependFunctor_obj_of_lt l K h]
  · rw [prependFunctor_obj_addNat, zeroAfter, zeroAfter, prependFunctor_obj_addNat]
    exact if_congr (by rw [Fin.lt_def, Fin.lt_def]; simp) rfl rfl

/-! ### Hybrid spaces and hybrid completions -/

/-- At all values of its first `k` indices a `k`-hybrid space is a complete `d`-fold Segal space in
the others. -/
theorem isCompleteNFoldSegal_prependFunctor {X : NUpleSimplicialSpace.{u} (d + k)}
    (hX : IsHybrid k X) (l : Fin k → SimplexCategory) :
    IsCompleteNFoldSegal ((prependFunctor l).op ⋙ X) := by
  have hs : ∀ (P : SimplicialObject SSet.{u} → Prop) (i : Fin d) (K : Fin d → SimplexCategory),
      P (X.slice (i.addNat k) ((prependFunctor l).obj K)) →
        P (NUpleSimplicialSpace.slice ((prependFunctor l).op ⋙ X) i K) := fun P i K h =>
    (congrArg (fun F : SimplexCategory ⥤ (Fin (d + k) → SimplexCategory) => P (F.op ⋙ X))
      (sliceFunctor_comp_prependFunctor l i K)).mpr h
  refine ⟨⟨fun i K => hs IsSegalSpace i K (hX.1.1 _ _), fun i K M => ?_⟩, fun K => hX.2.1 _,
    fun i K => hs IsCompleteSegalSpace i _ ?_⟩
  · let G := freezeFunctor (i.addNat k) ((prependFunctor l).obj K)
    have h : IsWeakEquivalence ((G.op ⋙ X).map ((prependFunctor l).map (toZero M)).op) := by
      refine IsWeakEquivalence.of_comp_left
        (hX.1.2 (i.addNat k) _ ((prependFunctor l).obj (zeroIndex d))) ?_
      rw [← Functor.map_comp]
      exact hX.1.2 (i.addNat k) _ ((prependFunctor l).obj M)
    exact (congrArg (fun F : (Fin d → SimplexCategory) ⥤ (Fin (d + k) → SimplexCategory) =>
      IsWeakEquivalence ((F.op ⋙ X).map (toZero M).op))
        (freezeFunctor_comp_prependFunctor l i K)).mpr h
  · rw [prependFunctor_zeroAfter]
    exact hX.2.2.1 (i.addNat k) (by simp) _

variable {X P P' Y Y' : NUpleSimplicialSpace.{u} (d + k)} {j : X ⟶ P} {c : P ⟶ Y} {j' : X ⟶ P'}
  {c' : P' ⟶ Y'}

/-- A map between hybrid completions of two replacements of `X` that commutes with the maps from `X`
is a weak homotopy equivalence at every level. -/
theorem IsHybridCompletion.isWeakEquivalence_app_of_comp_eq (hc : IsHybridCompletion k c)
    (hc' : IsHybridCompletion k c') (hj : ∀ K, IsWeakEquivalence (j.app K))
    (hj' : ∀ K, IsWeakEquivalence (j'.app K)) {h : Y ⟶ Y'} (w : (j ≫ c) ≫ h = j' ≫ c')
    (K : (Fin (d + k) → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (h.app K) := by
  obtain ⟨l, M, rfl⟩ := exists_eq_prependFunctor_obj K
  exact (hc.2.2 l).isWeakEquivalence_app_of_comp_eq (hc'.2.2 l)
    (j := Functor.whiskerLeft (prependFunctor l).op j)
    (j' := Functor.whiskerLeft (prependFunctor l).op j') (fun _ => hj _) (fun _ => hj' _)
    (h := Functor.whiskerLeft (prependFunctor l).op h)
    (congrArg (Functor.whiskerLeft (prependFunctor l).op) w) (op M)

/-- When a replacement of `X` is complete at some values of the first `k` indices, every hybrid
completion of a replacement of `X` receives it there by weak homotopy equivalences. -/
theorem IsHybridCompletion.isWeakEquivalence_comp_app (hc : IsHybridCompletion k c)
    (hj : ∀ K, IsWeakEquivalence (j.app K)) (l : Fin k → SimplexCategory)
    {Q : NUpleSimplicialSpace.{u} d} {i : (prependFunctor l).op ⋙ X ⟶ Q}
    (hi : ∀ K, IsWeakEquivalence (i.app K)) (hQ : IsCompleteNFoldSegal Q)
    (M : Fin d → SimplexCategory) :
    IsWeakEquivalence ((j ≫ c).app (op ((prependFunctor l).obj M))) :=
  (hc.2.2 l).isWeakEquivalence_comp_app_of_isCompleteNFoldSegal
    (j := Functor.whiskerLeft (prependFunctor l).op j) (fun _ => hj _) hi hQ (op M)

end FurtherTheorems.MonoidalTower
