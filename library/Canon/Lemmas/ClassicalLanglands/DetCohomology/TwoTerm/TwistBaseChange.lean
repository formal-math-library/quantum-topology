import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.BaseChange
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.TwistScalar

/-!
# Base change of the scalar of a twist

If an inclusion of two-term complexes and the identification of its cokernel are carried by a base
change to another inclusion, the scalar of the twist is carried by the map of rings.

## Main statements

* `DetCohomology.Inclusion.Classes.twistScalar_baseChange`.
-/

open Matrix Module

namespace DetCohomology

universe u v

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]

/-- A map between complexes with equal differentials that is the identity in both degrees has
determinant `1`. -/
theorem TwoTerm.Hom.det_eq_one_of_eq {m n : ℕ} {X Y : Matrix (Fin n) (Fin m) R} (h : X = Y)
    (f : TwoTerm.Hom ⟨m, n, X⟩ ⟨m, n, Y⟩) (h₀ : f.f₀ = 1) (h₁ : f.f₁ = 1) : f.det = 1 := by
  subst h
  rw [show f = TwoTerm.Hom.id _ from TwoTerm.Hom.ext h₀ h₁]
  exact TwoTerm.Hom.det_id _

/-- A standard vector in the first block. -/
theorem single_inl {A : Type*} [Zero A] [One A] {m n : ℕ} (i : Fin m) :
    (Pi.single (finSumFinEquiv (Sum.inl i)) 1 : Fin (m + n) → A) =
      Sum.elim (Pi.single i 1) 0 ∘ finSumFinEquiv.symm := by
  ext k
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k <;>
    simp [Pi.single_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

/-- A standard vector in the second block. -/
theorem single_inr {A : Type*} [Zero A] [One A] {m n : ℕ} (i : Fin n) :
    (Pi.single (finSumFinEquiv (Sum.inr i)) 1 : Fin (m + n) → A) =
      Sum.elim (0 : Fin m → A) (Pi.single i 1) ∘ finSumFinEquiv.symm := by
  ext k
  obtain ⟨k | k, rfl⟩ := finSumFinEquiv.surjective k <;>
    simp [Pi.single_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

variable {M₀ M₁ N₀ N₁ M₀' M₁' N₀' N₁' : Type v} [AddCommGroup M₀] [AddCommGroup M₁]
  [AddCommGroup N₀] [AddCommGroup N₁] [Module R M₀] [Module R M₁] [Module R N₀] [Module R N₁]
  [AddCommGroup M₀'] [AddCommGroup M₁'] [AddCommGroup N₀'] [AddCommGroup N₁']
  [Module R M₀'] [Module R M₁'] [Module R N₀'] [Module R N₁']
  [Module S M₀'] [Module S M₁'] [Module S N₀'] [Module S N₁']
  [IsScalarTower R S M₀'] [IsScalarTower R S M₁'] [IsScalarTower R S N₀'] [IsScalarTower R S N₁']
  {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁} {dS : M₀' →ₗ[S] M₁'} {dS' : N₀' →ₗ[S] N₁'}
  {j₀ : M₀ →ₗ[R] M₀'} {j₁ : M₁ →ₗ[R] M₁'} {k₀ : N₀ →ₗ[R] N₀'} {k₁ : N₁ →ₗ[R] N₁'}
  {I : Inclusion d d'} {J : Inclusion dS dS'}
  {T T' : Type*} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T'] [Module S T']

namespace Inclusion.Classes

variable (P : Classes I T) (Q : Classes J T') {q : T →ₗ[R] T'} {n : ℕ}

/-- The scalar of a twist commutes with base change. -/
theorem twistScalar_baseChange [Module.Projective R M₁] [Module.Projective R N₁]
    (hj : ∀ m, dS (j₀ m) = j₁ (d m)) (hj₀ : IsBaseChange S j₀) (hj₁ : IsBaseChange S j₁)
    (hk : ∀ m, dS' (k₀ m) = k₁ (d' m)) (hk₀ : IsBaseChange S k₀) (hk₁ : IsBaseChange S k₁)
    (hi₀ : ∀ m, J.i₀ (j₀ m) = k₀ (I.i₀ m)) (hi₁ : ∀ m, J.i₁ (j₁ m) = k₁ (I.i₁ m))
    (hq : ∀ (x : Submodule.comap d' (LinearMap.range I.i₁))
      (h : k₀ (x : N₀) ∈ Submodule.comap dS' (LinearMap.range J.i₁)),
      Q.cls ⟨k₀ x, h⟩ = q (P.cls x))
    (β : Basis (Fin n) R T) (β' : Basis (Fin n) S T') (hβ : ∀ j, β' j = q (β j))
    (a : Res d) (b : Res d') :
    Q.twistScalar (a.baseChange hj hj₀ hj₁) (b.baseChange hk hk₀ hk₁) β' =
      algebraMap R S (P.twistScalar a b β) := by
  obtain ⟨F, hF⟩ := P.exists_framing a β
  choose hm hc using hF
  have hmem : ∀ j, k₀ (F.τ j) ∈ Submodule.comap dS' (LinearMap.range J.i₁) := fun j => by
    refine ⟨j₁ (a.1.ψ₁ (F.e *ᵥ Pi.single j 1)), ?_⟩
    rw [hi₁, hk, F.eq]
  obtain ⟨G, hGτ, hGe⟩ := Q.exists_framing_of_lifts (a := (a.baseChange hj hj₀ hj₁).1) β'
    (fun j => ⟨k₀ (F.τ j), hmem j⟩)
    (fun j => by rw [hq ⟨F.τ j, hm j⟩ (hmem j), hc, hβ]) (F.e.map (algebraMap R S)) fun j => by
      have hs : (Pi.single j 1 : Fin n → S) = extendVec S (Pi.single j (1 : R)) := by
        ext i
        rcases eq_or_ne i j with rfl | h <;> simp [extendVec, *]
      rw [hs, map_mulVec_extendVec]
      show dS' (k₀ (F.τ j)) = _
      rw [ofColumns_extendVec, hi₁, hk, F.eq]
  have hG : Q.IsFramingOf β' G := fun j => by
    rw [hGτ]
    exact ⟨hmem j, by rw [hq ⟨F.τ j, hm j⟩ (hmem j), hc, hβ]⟩
  rw [Q.twistScalar_eq _ hG, P.twistScalar_eq b (fun j => ⟨hm j, hc j⟩), map_mul,
    ← transition_baseChange hk hk₀ hk₁]
  congr 1
  · simp [TwoTerm.Hom.extSign]
  rw [← transition_mul _ (Res.baseChange hk hk₀ hk₁ ⟨F.approx, F.isQuis_approx a.2⟩)]
  refine (congrArg (· * _) ?_).trans (one_mul _)
  have hd : G.approx.cx.d =
      (TwoTerm.map F.approx.cx (algebraMap R S)).d := by
    show (fromBlocks _ G.e 0 _).submatrix _ _ = ((fromBlocks _ F.e 0 _).submatrix _ _).map _
    rw [hGe, ← submatrix_map, fromBlocks_map]
    congr 2
    · ext i j
      simp
    · exact Subsingleton.elim _ _
  have hlift : Approx.IsLift G.approx (Approx.baseChange hk F.approx)
      ⟨1, 1, by rw [Matrix.mul_one, Matrix.one_mul]; exact hd.symm⟩ 0 := by
    constructor
    · intro x
      simp only [one_mulVec, LinearMap.zero_apply, add_zero]
      refine LinearMap.congr_fun (ext_single fun i => ?_) x
      rw [ofColumns_single]
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i | i
      · rw [single_inl, single_inl, G.approx_ψ₀, F.approx_ψ₀]
        simp [ofColumns_single, hi₀]
      · rw [single_inr, single_inr, G.approx_ψ₀, F.approx_ψ₀]
        simp [ofColumns_single, hGτ]
    · intro y
      simp only [one_mulVec, LinearMap.zero_apply, map_zero, add_zero]
      refine LinearMap.congr_fun (ext_single fun i => ?_) y
      rw [ofColumns_single]
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i | i
      · rw [single_inl, single_inl, G.approx_ψ₁, F.approx_ψ₁]
        simp [ofColumns_single, hi₁]
      · exact i.elim0
  rw [← det_eq_transition (a := ⟨G.approx, G.isQuis_approx (a.baseChange hj hj₀ hj₁).2⟩)
    (b := Res.baseChange hk hk₀ hk₁ ⟨F.approx, F.isQuis_approx a.2⟩) hlift]
  exact TwoTerm.Hom.det_eq_one_of_eq hd _ rfl rfl

end Inclusion.Classes

end DetCohomology
