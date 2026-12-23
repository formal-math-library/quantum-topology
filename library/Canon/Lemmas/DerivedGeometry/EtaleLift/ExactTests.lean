import Canon.Lemmas.DerivedGeometry.EtaleLift.CellDifferentials

/-!
# Tests of exact linear complexes

The free module on the cells of a cell extension, over an augmentation, is a complex that represents
the derivations.  If it is exact in positive degrees and has a projective cokernel in degree zero,
then it splits in positive degrees.  So the tests of the extension are null.

## Main results

* `DerivedGeometry.CellExtension.exists_splitting`
* `DerivedGeometry.CellExtension.nullTests_of_exact`
-/

universe u

open CategoryTheory CommDGAlgCat

noncomputable section

namespace DerivedGeometry.CellExtension

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (E : CellExtension R)
  {T : Type u} [CommRing T]

theorem degreeProj_degreeProj (m : ℤ) (x : E.Index →₀ T) :
    E.degreeProj T m (E.degreeProj T m x) = E.degreeProj T m x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single i a =>
    rw [degreeProj_single]
    split_ifs with h
    · rw [degreeProj_single, if_pos h]
    · rw [map_zero]

variable [Algebra k T] (ε : E.total.obj.carrier →ₐ[k] T)
  (hε₀ : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ E.total.obj.deg n, ε x = 0)
  (hεd : ∀ x, ε (E.total.obj.d x) = 0)
  (hproj : Module.Projective T ((E.Index →₀ T) ⧸
    (LinearMap.range (E.differentialD ε hε₀) ⊔ LinearMap.ker (E.degreeProj T 0))))
  (hex : ∀ (m : ℕ) (x : E.Index →₀ T), E.degreeProj T ((m : ℤ) + 1) x = x →
    E.differentialD ε hε₀ x = 0 → x ∈ LinearMap.range (E.differentialD ε hε₀))
include hεd hproj hex

/-- An exact linear complex with projective cokernel in degree zero splits. -/
theorem exists_splitting (m : ℕ) : ∃ σ : (E.Index →₀ T) →ₗ[T] (E.Index →₀ T), ∀ x,
    E.degreeProj T m x ∈ LinearMap.range (E.differentialD ε hε₀) →
      E.differentialD ε hε₀ (σ x) = E.degreeProj T m x := by
  set d := E.differentialD ε hε₀
  set P := E.degreeProj T
  have hPd : ∀ (m : ℤ) x, P m (d x) = d (P (m + 1) x) := E.degreeProj_differentialD ε hε₀
  have hPP : ∀ (m : ℤ) x, P m (P m x) = P m x := E.degreeProj_degreeProj
  have hlift : ∀ u : (E.Index →₀ T) →ₗ[T] (E.Index →₀ T), (∀ x, u x ∈ LinearMap.range d) →
      ∃ σ : (E.Index →₀ T) →ₗ[T] (E.Index →₀ T), ∀ x, d (σ x) = u x := fun u hu => by
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property d.rangeRestrict
      (u.codRestrict (LinearMap.range d) hu) d.surjective_rangeRestrict
    exact ⟨σ, fun x => congrArg Subtype.val (LinearMap.congr_fun hσ x)⟩
  induction m with
  | zero =>
    obtain ⟨τ, hτ⟩ := Module.projective_lifting_property
      (LinearMap.range d ⊔ LinearMap.ker (P 0)).mkQ LinearMap.id (Submodule.mkQ_surjective _)
    obtain ⟨σ, hσ⟩ := hlift (P 0 ∘ₗ (LinearMap.id -
      τ ∘ₗ (LinearMap.range d ⊔ LinearMap.ker (P 0)).mkQ)) fun x => by
        have h : x - τ ((LinearMap.range d ⊔ LinearMap.ker (P 0)).mkQ x) ∈
            LinearMap.range d ⊔ LinearMap.ker (P 0) := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
          exact (LinearMap.congr_fun hτ _).symm
        obtain ⟨_, ⟨a, rfl⟩, b, hb, he⟩ := Submodule.mem_sup.1 h
        refine ⟨P 1 a, ?_⟩
        show d (P 1 a) = P 0 (x - τ _)
        rw [← he, map_add, LinearMap.mem_ker.1 hb, add_zero, hPd]
        rfl
    refine ⟨σ, fun x hx => ?_⟩
    have h₀ : (LinearMap.range d ⊔ LinearMap.ker (P 0)).mkQ x = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_sup.2 ⟨P 0 x, hx, x - P 0 x, by
        rw [LinearMap.mem_ker, map_sub, hPP, sub_self], add_sub_cancel _ _⟩
    rw [hσ]
    show P 0 (x - τ _) = _
    rw [h₀, map_zero, sub_zero]
    rfl
  | succ m ih =>
    obtain ⟨σ, hσ⟩ := ih
    obtain ⟨σ', hσ'⟩ := hlift (P ((m : ℤ) + 1) ∘ₗ (LinearMap.id - σ ∘ₗ d ∘ₗ P ((m : ℤ) + 1)))
      fun x => by
        refine hex m _ (hPP _ _) ?_
        have h : P m (d (P ((m : ℤ) + 1) x)) = d (P ((m : ℤ) + 1) x) := by rw [hPd, hPP]
        have hr : P m (d (P ((m : ℤ) + 1) x)) ∈ LinearMap.range d := by
          rw [h]
          exact LinearMap.mem_range_self _ _
        show d (P _ (x - σ (d (P _ x)))) = 0
        rw [← hPd, map_sub, map_sub, hσ _ hr, h, h, hPd, sub_self]
    rw [Nat.cast_succ]
    refine ⟨σ', fun x ⟨y, hy⟩ => ?_⟩
    rw [hσ']
    show P _ (x - σ (d (P _ x))) = _
    rw [← hy, E.differentialD_differentialD ε hε₀ hεd, map_zero, sub_zero, hy]

/-- **Tests are null when the linear complex is exact** in positive degrees and has a projective
cokernel in degree zero. -/
theorem nullTests_of_exact {j : ℕ} (hj : 1 ≤ j) : NullTests E.incl ε j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  obtain ⟨σ, hσ⟩ := E.exists_splitting ε hε₀ hεd hproj hex m
  set d := E.differentialD ε hε₀
  set P := E.degreeProj T
  have hPd : ∀ (m : ℤ) x, P m (d x) = d (P (m + 1) x) := E.degreeProj_differentialD ε hε₀
  have hPP : ∀ (m : ℤ) x, P m (P m x) = P m x := E.degreeProj_degreeProj
  intro N _ _ _ _ D hD hDd
  rw [show ((1 + m : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring] at hD ⊢
  rw [add_sub_cancel_right]
  let L : (E.Index →₀ T) →ₗ[T] N := Finsupp.linearCombination T fun i => D (E.gen i)
  have hDL : ∀ x, D x = L (E.differential ε hε₀ x) :=
    E.eq_linearCombination_differential ε hε₀ hD.map_image hD.leibniz
  have hL : ∀ y, L (d y) = 0 ∧ L (P ((m : ℤ) + 1) y) = L y := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha.1, hb.1, add_zero, ha.2, hb.2, and_self]
    | single i a =>
      rw [show Finsupp.single i a = a • Finsupp.single i 1 by simp, map_smul, map_smul, map_smul,
        map_smul, map_smul, differentialD_single, ← hDL, hDd, smul_zero, degreeProj_single]
      refine ⟨rfl, congrArg (a • ·) ?_⟩
      split_ifs with h
      · rfl
      · rw [map_zero, Finsupp.linearCombination_single, hD.eq_zero_of_ne _ h _ (E.gen_mem i),
          smul_zero]
  refine ⟨_, E.isDerivationInto_comp_differential ε hε₀
    (L := L ∘ₗ P ((m : ℤ) + 1) ∘ₗ σ ∘ₗ P m) fun y => congrArg (fun w => L (P _ (σ w))) (hPP m y),
    fun x => ?_⟩
  show D x = L (P _ (σ (P _ (E.differential ε hε₀ (E.total.obj.d x)))))
  rw [E.differential_d ε hε₀ hεd, hDL]
  set z := E.differential ε hε₀ x
  obtain ⟨y, hy⟩ := hex m (P ((m : ℤ) + 1) (z - σ (P m (d z)))) (hPP _ _) (by
    show d _ = 0
    have hr : P m (P m (d z)) ∈ LinearMap.range d := by
      rw [hPP, hPd]
      exact LinearMap.mem_range_self _ _
    rw [← hPd, map_sub, hσ _ hr, map_sub, hPP, hPP, sub_self])
  have h := (hL y).1
  rw [hy, map_sub, map_sub, sub_eq_zero, (hL z).2] at h
  exact h

end DerivedGeometry.CellExtension

end
