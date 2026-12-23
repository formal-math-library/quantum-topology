import Canon.Lemmas.AltlandZirnbauer.CliffordModes

/-!
# Kitaev's form of the two complex classes

A system of class A or AIII is cut out of `ℂ^n` with an even or odd number of anticommuting
Hermitian involutions, and all such spaces occur.

## Main results

* `AltlandZirnbauer.ClassSpace.biTotal_complexClifford`: the dictionary.
-/

noncomputable section

namespace AltlandZirnbauer

open FreeFermion Matrix
open scoped InnerProductSpace

namespace ModeSymm

variable {a c : ℤˣ}

/-- Without symmetries this is class A. -/
theorem givesClass_A (s : Fin 0 → ℤˣ) : GivesClass Empty a c s .A := by
  have h (V : ClassSpace .A) (D : ModeSymm Empty V.carrier a s) : D.Extends c V :=
    extends_of_iff fun A => ⟨fun h => ⟨h.1, fun _ h => (nomatch h), fun _ h => (nomatch h),
      fun h => nomatch h⟩, fun h => ⟨h.1, fun t => t.elim, fun i => i.elim0⟩⟩
  have hD (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
      Nonempty (ModeSymm Empty E a s) :=
    ⟨{ J := Empty.elim
       f := Fin.elim0
       inner_J := fun t => t.elim
       J_J := fun t => t.elim
       inner_f := fun i => i.elim0
       f_f := fun i => i.elim0
       f_anti := fun i => i.elim0
       f_J := fun i => i.elim0 }⟩
  refine ⟨fun V => ?_, fun E _ _ _ D => ?_⟩
  · obtain ⟨D⟩ := hD V.carrier
    exact ⟨V.carrier, _, _, V.finiteDimensional, D, h V D⟩
  · let V : ClassSpace .A :=
      { carrier := E
        finiteDimensional := inferInstance
        timeReversalOp := fun _ h => nomatch h
        particleHoleOp := fun _ h => nomatch h
        chiralOp := fun h => nomatch h
        timeReversalOp_sq := fun _ h => nomatch h
        particleHoleOp_sq := fun _ h => nomatch h
        commute_ops := fun _ h => nomatch h
        chiralOp_sq := fun h => nomatch h }
    exact ⟨V, h V D⟩

/-- With one involution this is class AIII. -/
theorem givesClass_AIII (s : Fin 1 → ℤˣ) : GivesClass Empty a c s .AIII := by
  have h (V : ClassSpace .AIII) (D : ModeSymm Empty V.carrier a s)
      (hS : ∀ x, D.f 0 x = V.chiralOp rfl x) : D.Extends c V :=
    extends_of_iff fun A => ⟨fun h => ⟨h.1, fun _ h => (nomatch h), fun _ h => (nomatch h),
      fun _ k x => by simpa only [hS] using h.2.2 0 k x⟩, fun h => ⟨h.1, fun t => t.elim,
        fun i k x => by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          simpa only [hS] using h.2.2.2 rfl k x⟩⟩
  refine ⟨fun V => ?_, fun E _ _ _ D => ?_⟩
  · let S := V.chiralOp rfl
    have hSS : ∀ x, S (S x) = x := V.chiralOp_sq rfl
    let D : ModeSymm Empty V.carrier a s :=
      { J := Empty.elim
        f := fun _ => S.toLinearEquiv.toLinearMap
        inner_J := fun t => t.elim
        J_J := fun t => t.elim
        inner_f := fun _ x y => by
          have h := S.inner_map_map x (S y)
          rwa [hSS] at h
        f_f := fun _ => hSS
        f_anti := fun i l h => (h (Subsingleton.elim _ _)).elim
        f_J := fun _ t => t.elim }
    exact ⟨V.carrier, _, _, V.finiteDimensional, D, h V D fun _ => rfl⟩
  · let S : E ≃ₗᵢ[ℂ] E :=
      { LinearEquiv.ofInvolutive (D.f 0) (D.f_f 0) with
        norm_map' := fun x => by
          have h := D.inner_f 0 x (D.f 0 x)
          rw [D.f_f, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
          exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by exact_mod_cast h) }
    let V : ClassSpace .AIII :=
      { carrier := E
        finiteDimensional := inferInstance
        timeReversalOp := fun _ h => nomatch h
        particleHoleOp := fun _ h => nomatch h
        chiralOp := fun _ => S
        timeReversalOp_sq := fun _ h => nomatch h
        particleHoleOp_sq := fun _ h => nomatch h
        commute_ops := fun _ h => nomatch h
        chiralOp_sq := fun _ => D.f_f 0 }
    exact ⟨V, h V D fun _ => rfl⟩

/-- Clifford generators alone describe the complex class of their number. -/
theorem givesClass_complex {L : CartanLabel} (m : ℕ) (s : Fin m → ℤˣ) (hL : L.degree = .inr m) :
    GivesClass Empty a c s L := by
  induction m using Nat.twoStepInduction with
  | zero =>
    obtain rfl : L = .A := (by decide : ∀ L : CartanLabel, L.degree = .inr 0 → L = .A) L hL
    exact givesClass_A s
  | one =>
    obtain rfl : L = .AIII := (by decide : ∀ L : CartanLabel, L.degree = .inr 1 → L = .AIII) L hL
    exact givesClass_AIII s
  | more m ih _ =>
    exact (ih _ (by rw [hL, Nat.cast_add, show ((2 : ℕ) : ZMod 2) = 0 from rfl, add_zero])).add_two
      fun t => t.elim

end ModeSymm

/-- Kitaev's form of the two complex classes.  Let `m` modulo `2` be the index of `L`.  Systems `V`
of class `L`, and spaces `ℂ^n` with `m` anticommuting Hermitian involutions `e i`, match in both
directions: every `V` belongs to some `e` and every `e` to some `V`.  Then `V` lies in `ℂ^n`, and
its admissible families `H` are the restrictions of exactly the families of Hermitian invertible
matrices that anticommute with every `e i`. -/
theorem ClassSpace.biTotal_complexClifford {L : CartanLabel} {m : ℕ} (hL : L.degree = .inr m) :
    Relator.BiTotal fun (V : ClassSpace L)
      (e : Σ n, {e : Fin m → Matrix (Fin n) (Fin n) ℂ // ∀ i, (e i)ᴴ = e i ∧ e i * e i = 1 ∧
        ∀ l ≠ i, e i * e l = -(e l * e i)}) =>
      ∃ (j : V.carrier →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin e.1))
        (φ : (V.carrier →L[ℂ] V.carrier) →ₗ[ℂ] Matrix (Fin e.1) (Fin e.1) ℂ),
        (∀ B v, φ B *ᵥ j v = j (B v)) ∧
          ∀ {K : Type} [Neg K] (X : K → Matrix (Fin e.1) (Fin e.1) ℂ),
            (∃ H, V.IsAdmissible H ∧ ∀ k, X k = φ (H k)) ↔
              ∀ k, (X k)ᴴ = X k ∧ IsUnit (X k) ∧ ∀ i, e.2.1 i * X k = -(X k * e.2.1 i) := by
  obtain ⟨h₁, h₂⟩ := ModeSymm.givesClass_complex (a := 1) (c := 1) m 1 hL
  refine ⟨fun V => ?_, fun ⟨n, e, he⟩ => ?_⟩
  · obtain ⟨E, _, _, _, D, h⟩ := h₁ V
    let b := stdOrthonormalBasis ℂ E
    let F := fun i => matOf b b (D.f i)
    have hF : ∀ i x, F i *ᵥ coord b x = coord b (D.f i x) := fun i => matOf_mulVec b b (D.f i)
    have hb : ∀ y, (b.repr y).ofLp = coord b y := fun y => funext fun i => b.repr_apply_apply _ i
    obtain ⟨j, φ, hj, hφ⟩ := h.exists_matrix b.repr
    refine ⟨⟨_, F, fun i => ⟨?_, ?_, fun l hl => ?_⟩⟩, j, φ, hj, fun X => ?_⟩
    · ext l j
      simp only [F, matOf, conjTranspose_apply, Matrix.of_apply, Complex.star_def, inner_conj_symm]
      exact D.inner_f i _ _
    · exact eq_of_coord b fun x => by rw [← mulVec_mulVec, hF, hF, D.f_f, one_mulVec]
    · refine eq_of_coord b fun x => ?_
      rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hF, hF, hF, hF, D.f_anti i l hl.symm]
      exact funext fun i => by simp [coord]
    · obtain ⟨A, hA, h⟩ := hφ X
      exact h.trans ((D.isGapped_iff_matrix 1 b.repr (F := F) (fun i x => by rw [hb, hb, hF]) X A
        hA).trans (and_iff_left fun t => t.elim))
  · have hT : ∀ M N : Matrix (Fin n) (Fin n) ℂ, ∀ x, toEuclideanCLM (𝕜 := ℂ) M
        (toEuclideanCLM (𝕜 := ℂ) N x) = toEuclideanCLM (𝕜 := ℂ) (M * N) x := fun M N x => by
      rw [map_mul]; rfl
    let D : ModeSymm Empty (EuclideanSpace ℂ (Fin n)) 1 (1 : Fin m → ℤˣ) :=
      { J := Empty.elim
        f := fun i => (toEuclideanCLM (𝕜 := ℂ) (e i)).toLinearMap
        inner_J := fun t => t.elim
        J_J := fun t => t.elim
        inner_f := fun i => isSymmetric_toEuclideanLin_iff.2 (he i).1
        f_f := fun i x => (hT _ _ x).trans (by rw [(he i).2.1, map_one]; rfl)
        f_anti := fun i l h x => (hT _ _ x).trans (by
          rw [(he i).2.2 l h.symm, map_neg]
          exact congrArg Neg.neg (hT _ _ x).symm)
        f_J := fun _ t => t.elim }
    obtain ⟨V, h⟩ := h₂ _ D
    obtain ⟨j, φ, hj, hφ⟩ := h.exists_matrix (.refl ℂ _)
    refine ⟨V, j, φ, hj, fun X => ?_⟩
    obtain ⟨A, hA, h⟩ := hφ X
    exact h.trans ((D.isGapped_iff_matrix 1 (.refl ℂ _) (F := e) (fun i x => rfl) X A hA).trans
      (and_iff_left fun t => t.elim))

end AltlandZirnbauer

end
