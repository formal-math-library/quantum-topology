/-
The degeneracies of complete Segal spaces are homotopy monomorphisms.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.HomotopyMonomorphism
import Canon.HigherCat.DwyerKan.Witnesses.FullyFaithfulComplete
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers
import Canon.HigherCat.NFold

/-!
# The objects of a complete Segal space among its chains

In a complete Segal space the objects are the invertible arrows, which form a union of components
of all arrows.  By the Segal condition the degeneracy from the objects to the chains of any
length is then a homotopy monomorphism, and direction by direction so are the degeneracies
between the levels of a complete `n`-fold Segal space which lower trailing entries to `0`.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_diag_map_const`
* `HigherCat.Bridge.isHomotopyPullback_diag_map_of_isIso_or`
-/

universe u

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat.Bridge

variable {X : SimplicialObject SSet.{u}}

/-- In a complete Segal space the degeneracy to the arrows is a homotopy monomorphism. -/
theorem isHomotopyPullback_diag_σ_zero (hX : IsCompleteSegalSpace X) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (X.σ (n := 0) 0) (X.σ (n := 0) 0) := by
  have := hX.1.1 0
  have := hX.1.1 1
  have := kanComplex_invSpace hX.1.1
  have := fibration_invSpace_ι hX.1.1
  rw [← toInvSpace_ι]
  exact isHomotopyPullback_diag_comp (isHomotopyPullback_diag_of_isWeakEquivalence hX.2)
    (isHomotopyPullback_diag_of_mono _)

/-- In a complete Segal space the degeneracy from the objects to the chains of any length is a
homotopy monomorphism. -/
theorem isHomotopyPullback_diag_map_const (hX : IsCompleteSegalSpace X) :
    ∀ a : SimplexCategory, IsHomotopyPullback (𝟙 _) (𝟙 _) (X.map (a.const ⦋0⦌ 0).op)
      (X.map (a.const ⦋0⦌ 0).op) := by
  intro a
  induction a using SimplexCategory.rec with | _ j => ?_
  induction j with
  | zero =>
    have := hX.1.1 0
    have e : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.const_eq_id
    rw [e, op_id, CategoryTheory.Functor.map_id]
    exact isHomotopyPullback_diag_of_isWeakEquivalence (isWeakEquivalence_id _)
  | succ j ih =>
    have := hX.1.1 0
    have := hX.1.1 1
    have := hX.1.1 j
    have := hX.1.1 (j + 1)
    let p := X.map (SimplexCategory.const ⦋0⦌ ⦋j⦌ (Fin.last j)).op
    let q := X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
    have := kanComplex_hoPullback p q
    have := kanComplex_hoPullback (𝟙 (X _⦋0⦌)) (𝟙 (X _⦋0⦌))
    have hσ : IsHomotopyPullback (𝟙 _) (𝟙 _)
        (X.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op)
        (X.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op) := by
      have e : (⦋1⦌ : SimplexCategory).const ⦋0⦌ 0 = SimplexCategory.σ 0 := Subsingleton.elim _ _
      rw [e]
      exact isHomotopyPullback_diag_σ_zero hX
    have wp : 𝟙 (X _⦋0⦌) ≫ 𝟙 _ = X.map ((⦋j⦌ : SimplexCategory).const ⦋0⦌ 0).op ≫ p := by
      rw [Category.comp_id, ← Functor.map_comp, ← op_comp,
        Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋j⦌ (Fin.last j) ≫
          (⦋j⦌ : SimplexCategory).const ⦋0⦌ 0) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    have wq : 𝟙 (X _⦋0⦌) ≫ 𝟙 _ = X.map ((⦋1⦌ : SimplexCategory).const ⦋0⦌ 0).op ≫ q := by
      rw [Category.comp_id, ← Functor.map_comp, ← op_comp,
        Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫
          (⦋1⦌ : SimplexCategory).const ⦋0⦌ 0) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    have sq := hX.1.isHomotopyPullback_segal (m := j) (n := 1) (N := j + 1) rfl
    refine (isHomotopyPullback_diag_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
      sq.isWeakEquivalence_lift ?_).2 (isHomotopyPullback_diag_comp
        (isHomotopyPullback_diag_of_isWeakEquivalence
          (isWeakEquivalence_hoPullback_lift_id_left (𝟙 (X _⦋0⦌))))
        (isHomotopyPullback_diag_hoPullback_map wp wq ih hσ
          (isHomotopyPullback_diag_of_isWeakEquivalence (isWeakEquivalence_id _))))
    rw [Category.id_comp, hoPullback.comp_lift, hoPullback.lift_map]
    refine hoPullback.lift_congr _ ?_ ?_ <;>
      rw [Category.id_comp, ← Functor.map_comp, ← op_comp] <;>
      exact congrArg (fun e => X.map (Quiver.Hom.op e)) (Subsingleton.elim _ _)

/-- In a complete `n`-fold Segal space a degeneracy which lowers some entries of the index to
`0`, with only zeros after them, is a homotopy monomorphism. -/
theorem isHomotopyPullback_diag_map_of_isIso_or {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (hX : IsCompleteNFoldSegal X) {k k₀ : Fin n → SimplexCategory} (f : k ⟶ k₀)
    (hf : ∀ i, IsIso (f i) ∨ ∀ j, i ≤ j → k₀ j = ⦋0⦌) :
    IsHomotopyPullback (𝟙 _) (𝟙 _) (X.map f.op) (X.map f.op) := by
  suffices key : ∀ (c : ℕ) (k : Fin n → SimplexCategory) (f : k ⟶ k₀),
      (∀ i, IsIso (f i) ∨ ∀ j, i ≤ j → k₀ j = ⦋0⦌) → (∀ i : Fin n, c ≤ i → IsIso (f i)) →
      IsHomotopyPullback (𝟙 _) (𝟙 _) (X.map f.op) (X.map f.op) from
    key n k f hf fun i hi => absurd i.2 (not_lt.2 hi)
  clear hf f k
  intro c
  induction c with
  | zero =>
    intro k f _ hiso
    have := hX.2.1 k
    have := hX.2.1 k₀
    have := fun i => hiso i (Nat.zero_le _)
    have := (isIso_pi_iff f).2 this
    exact isHomotopyPullback_diag_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
  | succ c ih =>
    intro k f hf hiso
    by_cases hc : ∀ i : Fin n, c = i → IsIso (f i)
    · exact ih k f hf fun i hi => hi.eq_or_lt.elim (hc i) (hiso i)
    push Not at hc
    obtain ⟨i, rfl, hi⟩ := hc
    have hz₀ := (hf i).resolve_left hi
    have hz : zeroAfter i k = k := funext fun j => by
      by_cases hij : i < j
      · have := hiso j hij
        exact (if_pos hij).trans ((hz₀ j hij.le).symm.trans
          (SimplexCategory.skeletal ⟨(asIso (f j)).symm⟩))
      · exact if_neg hij
    have hcss := hX.2.2 i k
    rw [hz] at hcss
    obtain ⟨a, e⟩ : ∃ a, (sliceFunctor i k).obj a = k := ⟨k i, funext fun j => by
      by_cases h : j = i
      · subst h; simp [sliceFunctor]
      · simp [sliceFunctor, h]⟩
    let g : (sliceFunctor i k).obj a ⟶ (sliceFunctor i k).obj ⦋0⦌ :=
      (sliceFunctor i k).map (a.const ⦋0⦌ 0)
    have hg : ∀ j, j ≠ i → IsIso (g j) := fun j hj => by
      have : ∀ F : SimplexCategory ⥤ SimplexCategory, F = (Functor.const _).obj (k j) →
          IsIso (F.map (a.const ⦋0⦌ 0)) := by
        rintro _ rfl
        exact inferInstanceAs (IsIso (𝟙 (k j)))
      exact this _ (if_neg hj)
    have hterm : ∀ {x y : SimplexCategory} (φ : x ⟶ y), x = ⦋0⦌ → y = ⦋0⦌ → IsIso φ := by
      rintro x y φ rfl rfl
      rw [Subsingleton.elim φ (𝟙 _)]
      infer_instance
    have h0 : (sliceFunctor i k).obj ⦋0⦌ i = ⦋0⦌ := by simp [sliceFunctor]
    let f₁ : (sliceFunctor i k).obj a ⟶ k₀ := eqToHom e ≫ f
    have hf₁ : ∀ j, IsIso (f j) → IsIso (f₁ j) := fun j _ => by
      show IsIso ((eqToHom e) j ≫ f j)
      have : IsIso ((eqToHom e) j) := (isIso_pi_iff _).1 inferInstance j
      infer_instance
    let f' : (sliceFunctor i k).obj ⦋0⦌ ⟶ k₀ := fun j =>
      if h : j = i then eqToHom (by rw [h, h0, hz₀ i le_rfl])
      else have := hg j h; inv (g j) ≫ f₁ j
    have hf' : ∀ j, j = i ∨ IsIso (f j) → IsIso (f' j) := fun j hj => by
      by_cases h : j = i
      · subst h
        exact hterm _ h0 (hz₀ _ le_rfl)
      · have := hg j h
        have := hf₁ j (hj.resolve_left h)
        simp only [f', dif_neg h]
        infer_instance
    have hgf : g ≫ f' = f₁ := funext fun j => by
      show g j ≫ f' j = f₁ j
      by_cases h : j = i
      · subst h
        exact SimplexCategory.isTerminalZero.hom_ext
          (g j ≫ f' j ≫ eqToHom (hz₀ j le_rfl)) (f₁ j ≫ eqToHom (hz₀ j le_rfl)) |>
            fun t => (cancel_mono (eqToHom (hz₀ j le_rfl))).1 ((Category.assoc _ _ _).trans t)
      · have := hg j h
        simp only [f', dif_neg h, IsIso.hom_inv_id_assoc]
    have := hX.2.1 k₀
    have := hX.2.1 k
    have := hX.2.1 ((sliceFunctor i k).obj ⦋0⦌)
    have := hX.2.1 ((sliceFunctor i k).obj a)
    have hfg : IsHomotopyPullback (𝟙 _) (𝟙 _) (X.map f'.op) (X.map f'.op) := by
      refine ih _ f' (fun j => (hf j).imp_left fun h => hf' j (Or.inr h)) fun j hj => hf' j ?_
      exact (eq_or_ne j i).imp_right fun hne => hiso j (by
        have : (j : ℕ) ≠ i := Fin.val_ne_of_ne hne
        omega)
    have hs : IsHomotopyPullback (𝟙 _) (𝟙 _) (X.map g.op) (X.map g.op) :=
      isHomotopyPullback_diag_map_const hcss a
    have h := isHomotopyPullback_diag_comp (isHomotopyPullback_diag_comp hfg hs)
      (isHomotopyPullback_diag_of_isWeakEquivalence
        (isWeakEquivalence_of_isIso (X.map (eqToHom e.symm).op)))
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp, hgf] at h
    simpa [f₁] using h

end HigherCat.Bridge
