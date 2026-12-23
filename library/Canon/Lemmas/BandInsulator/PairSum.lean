import Canon.Lemmas.BandInsulator.BundleSystems

/-!
# The direct sum of two pairs of Hamiltonians

Two free systems with two gapped Hamiltonians each have a direct sum, and only one up to
isomorphism.

## Main definitions

* `AltlandZirnbauer.InsulatorPair.Intertwines`: fields that commute with the symmetries and with
  both Hamiltonians.

## Main results

* `AltlandZirnbauer.InsulatorPair.isDirectSum_iff`: direct sums in terms of fields.
* `AltlandZirnbauer.InsulatorPair.exists_forall_isDirectSum_iff`: existence and uniqueness.
-/

noncomputable section

open Matrix KTheory FurtherTheory.BandInsulator

namespace AltlandZirnbauer.InsulatorPair

variable {d : ℕ} {σ : LatticeSymmetry d} {A B P Q : InsulatorPair σ}

/-- A field of maps between the bands of two pairs that commutes with the symmetries and with both
Hamiltonians. -/
structure Intertwines (P Q : InsulatorPair σ)
    (W : σ.twist.space → Matrix (Fin Q.system.rank) (Fin P.system.rank) ℂ) : Prop where
  /-- It commutes with the first Hamiltonians. -/
  first : IsIntertwiner (⟨P.system, P.first⟩ : GappedSystem σ) ⟨Q.system, Q.first⟩ W
  /-- It commutes with the second Hamiltonians. -/
  second : IsIntertwiner (⟨P.system, P.second⟩ : GappedSystem σ) ⟨Q.system, Q.second⟩ W

/-- A direct sum in terms of fields: two intertwiners onto the summands, which together are an
isometry. -/
theorem isDirectSum_iff : A.IsDirectSum P Q ↔ ∃ U V, Intertwines A P U ∧ Intertwines A Q V ∧
    (∀ χ, U χ * (U χ)ᴴ = P.system.projMatrix χ) ∧ (∀ χ, V χ * (V χ)ᴴ = Q.system.projMatrix χ) ∧
      (∀ χ, U χ * (V χ)ᴴ = 0) ∧
        ∀ χ, (U χ)ᴴ * U χ + (V χ)ᴴ * V χ = A.system.projMatrix χ := by
  constructor
  · rintro ⟨e, he, h₁, h₂⟩
    obtain ⟨s, hs⟩ := LatticeSystem.exists_splitting he
    obtain ⟨l₁, r₁⟩ := hs _ _ _ h₁
    obtain ⟨l₂, r₂⟩ := hs _ _ _ h₂
    have hl : A.system.bandFrame.Intertwines P.system.bandFrame s.left :=
      ⟨s.left.continuous, s.proj_mul_left, s.left_mul_proj, s.left_equiv⟩
    have hr : A.system.bandFrame.Intertwines Q.system.bandFrame s.right :=
      ⟨s.right.continuous, s.proj_mul_right, s.right_mul_proj, s.right_equiv⟩
    exact ⟨s.left, s.right, ⟨⟨hl, l₁⟩, ⟨hl, l₂⟩⟩, ⟨⟨hr, r₁⟩, ⟨hr, r₂⟩⟩, s.left_coisometry,
      s.right_coisometry, s.left_right, s.isometry⟩
  · rintro ⟨U, V, hU, hV, hUU, hVV, hUV, hA⟩
    let s : LatticeSystem.Splitting A.system P.system Q.system :=
      ⟨⟨U, hU.first.band.continuous⟩, ⟨V, hV.first.band.continuous⟩, hUU, hVV, hUV, hA,
        hU.first.band.equiv, hV.first.band.equiv⟩
    exact ⟨s.equiv, s.isSumMap, s.equiv_op hU.first.field hV.first.field,
      s.equiv_op hU.second.field hV.second.field⟩

/-- An isomorphism of pairs in terms of fields: an isometry of the bands that commutes with the
symmetries and with both Hamiltonians. -/
theorem exists_isometry_iff (A B : InsulatorPair σ) :
    (∃ W, Intertwines B A W ∧ (∀ χ, (W χ)ᴴ * W χ = B.system.projMatrix χ) ∧
        ∀ χ, W χ * (W χ)ᴴ = A.system.projMatrix χ) ↔
      ∃ u : B.system.space ≃ₗᵢ[ℂ] A.system.space,
        (∀ g v, u (B.system.rep g v) = A.system.rep g (u v)) ∧
        (∀ v, u (B.first.op v) = A.first.op (u v)) ∧
        (∀ v, u (B.second.op v) = A.second.op (u v)) ∧
        ∃ U, σ.HasBlochSymbol 1 (fun f =>
          A.system.frame (u (Function.invFun B.system.frame (B.system.projOp f)))) U := by
  obtain ⟨Z, hZ⟩ := exists_subsingleton_space σ
  constructor
  · rintro ⟨W, hW, hl, hr⟩
    obtain ⟨s, hs, hs'⟩ := LatticeSystem.exists_isoSplitting (R := Z.system) (projMatrix_eq_zero hZ)
      hW.first.band hl hr
    obtain ⟨he, hU, -⟩ := s.isSumMap
    have h₁ := s.equiv_op (H := B.first) (HQ := A.first) (HR := Z.hamiltonian)
      (fun χ => by rw [hs]; exact hW.first.field χ) fun χ => by simp [hs']
    have h₂ := s.equiv_op (H := B.second) (HQ := A.second) (HR := Z.hamiltonian)
      (fun χ => by rw [hs]; exact hW.second.field χ) fun χ => by simp [hs']
    exact ⟨s.equiv.trans (fstIsometry _ _), fun g v => congrArg (fun w => w.fst) (he g v),
      fun v => congrArg (fun w => w.fst) (h₁ v), fun v => congrArg (fun w => w.fst) (h₂ v), hU⟩
  · rintro ⟨u, hu, h₁, h₂, hU⟩
    obtain ⟨s, hs⟩ := LatticeSystem.exists_splitting (isSumMap_of_isometry hZ hu hU)
    have key := fun (H : B.system.Hamiltonian) (K : A.system.Hamiltonian)
      (h : ∀ v, u (H.op v) = K.op (u v)) => (hs H K Z.hamiltonian fun v =>
        WithLp.ofLp_injective 2 (Prod.ext (h v) (Subsingleton.elim _ _))).1
    have hW : B.system.bandFrame.Intertwines A.system.bandFrame s.left :=
      ⟨s.left.continuous, s.proj_mul_left, s.left_mul_proj, s.left_equiv⟩
    have hl : ∀ χ, (s.left χ)ᴴ * s.left χ = B.system.projMatrix χ := fun χ => by
      rw [← s.isometry, ← s.proj_mul_right, projMatrix_eq_zero hZ, Matrix.zero_mul,
        Matrix.mul_zero, add_zero]
    exact ⟨s.left, ⟨⟨hW, key _ _ h₁⟩, ⟨hW, key _ _ h₂⟩⟩, hl, s.left_coisometry⟩

/-- The field between two sums that fixes the summands is an isometry of the bands. -/
lemma conjTranspose_mul_self_add {N M K L : Type} [Fintype N] [Fintype M] [Fintype K] [Fintype L]
    {U : Matrix K N ℂ} {V : Matrix L N ℂ} {U' : Matrix K M ℂ} {V' : Matrix L M ℂ}
    (h₁ : U' * U'ᴴ * U = U) (h₂ : V' * V'ᴴ * V = V) (h₃ : U' * V'ᴴ = 0) :
    (U'ᴴ * U + V'ᴴ * V)ᴴ * (U'ᴴ * U + V'ᴴ * V) = Uᴴ * U + Vᴴ * V := by
  have h₄ : V' * U'ᴴ = 0 := by simpa using congrArg conjTranspose h₃
  simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_assoc] at h₁ h₂ ⊢
  rw [h₁, h₂, ← Matrix.mul_assoc V', h₄, ← Matrix.mul_assoc U' V'ᴴ, h₃]
  simp

/-- **The direct sum of two pairs of Hamiltonians** exists, and the other direct sums are the pairs
isomorphic to it: an isometry commutes with the representations and with both Hamiltonians and has a
continuous Bloch symbol. -/
theorem exists_forall_isDirectSum_iff (P Q : InsulatorPair σ) :
    ∃ A : InsulatorPair σ, ∀ B : InsulatorPair σ, B.IsDirectSum P Q ↔
      ∃ u : B.system.space ≃ₗᵢ[ℂ] A.system.space,
        (∀ g v, u (B.system.rep g v) = A.system.rep g (u v)) ∧
        (∀ v, u (B.first.op v) = A.first.op (u v)) ∧
        (∀ v, u (B.second.op v) = A.second.op (u v)) ∧
        ∃ U, σ.HasBlochSymbol 1 (fun f =>
          A.system.frame (u (Function.invFun B.system.frame (B.system.projOp f)))) U := by
  obtain ⟨A, hA⟩ := P.exists_isDirectSum Q
  obtain ⟨U, V, hU, hV, hUU, hVV, hUV, hAA⟩ := isDirectSum_iff.1 hA
  refine ⟨A, fun B => Iff.trans ⟨fun hB => ?_, ?_⟩ (exists_isometry_iff A B)⟩
  · obtain ⟨U', V', hU', hV', hUU', hVV', hUV', hBB⟩ := isDirectSum_iff.1 hB
    refine ⟨_, ⟨(hU.first.adjoint.comp hU'.first).add (hV.first.adjoint.comp hV'.first),
      (hU.second.adjoint.comp hU'.second).add (hV.second.adjoint.comp hV'.second)⟩,
      fun χ => ?_, fun χ => ?_⟩
    · refine (conjTranspose_mul_self_add ?_ ?_ (hUV χ)).trans (hBB χ)
      · rw [hUU]; exact hU'.first.band.proj_mul χ
      · rw [hVV]; exact hV'.first.band.proj_mul χ
    · refine Eq.trans ?_ ((conjTranspose_mul_self_add (U := U χ) (V := V χ) ?_ ?_
        (hUV' χ)).trans (hAA χ))
      · simp
      · rw [hUU']; exact hU.first.band.proj_mul χ
      · rw [hVV']; exact hV.first.band.proj_mul χ
  · rintro ⟨W, hW, hl, hr⟩
    have key : ∀ {K L : Type} [Fintype K] [Fintype L] (χ : σ.twist.space)
        (S : Matrix K (Fin A.system.rank) ℂ) (T : Matrix L (Fin A.system.rank) ℂ),
        S * A.system.projMatrix χ = S → S * W χ * (T * W χ)ᴴ = S * Tᴴ := fun χ S T hS => by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W χ), hr, ← Matrix.mul_assoc, hS]
    refine isDirectSum_iff.2 ⟨_, _, ⟨hU.first.comp hW.first, hU.second.comp hW.second⟩,
      ⟨hV.first.comp hW.first, hV.second.comp hW.second⟩,
      fun χ => (key χ _ _ (hU.first.band.mul_proj χ)).trans (hUU χ),
      fun χ => (key χ _ _ (hV.first.band.mul_proj χ)).trans (hVV χ),
      fun χ => (key χ _ _ (hU.first.band.mul_proj χ)).trans (hUV χ), fun χ => ?_⟩
    rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc (V χ)ᴴ, ← Matrix.add_mul, hAA, ← hl]
    exact congrArg ((W χ)ᴴ * ·) (hW.first.band.proj_mul χ)

end AltlandZirnbauer.InsulatorPair

end
