import Canon.Lemmas.Surface.StandardGenerators.Presentation

/-!
# The group of a surface with two boundary circles at one of them

The fundamental group of a surface of genus `k` with two boundary circles `γ`, `δ`, at a point of
`γ`, is free on the generators of `k` handles and the class of `γ`, and a conjugate of the class
of `δ` is, up to signs, their relator times that class.

## Main results

* `FiniteTypeFoundations.SeparatingFrame.exists_frame_twoBoundary`: the frame.
-/

open MulOpposite Surface Topology FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations.SeparatingFrame

/-- The element `g` or its inverse represents the loop that runs once along `γ`. -/
theorem exists_zpow_representsLoop {X : Type*} [TopologicalSpace X] {x : X}
    {g : FundamentalGroup X x} {γ : C(Circle, X)} (ε : ℤˣ)
    (h : RepresentsLoop g (γ.comp ⟨fun z : Circle => z ^ ((ε : ℤˣ) : ℤ), continuous_zpow _⟩)) :
    RepresentsLoop (g ^ (ε : ℤ)) γ := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [show γ.comp ⟨fun z : Circle => z ^ ((1 : ℤˣ) : ℤ), continuous_zpow _⟩ = γ from
      ContinuousMap.ext fun z => by simp] at h
    simpa using h
  · have h' := h.inv (γ' := γ) fun z => by simp
    simpa using h'

/-- **The frame of a surface with two boundary circles.** -/
theorem exists_frame_twoBoundary {A : Type} [TopologicalSpace A] {k : ℕ} (hA : IsOfType A k 2 0)
    (γ δ : C(Circle, A)) (hγi : Function.Injective γ) (hδi : Function.Injective δ)
    (hγb : ∀ z, ¬ IsPlanarAt (γ z)) (hδb : ∀ z, ¬ IsPlanarAt (δ z))
    (hd : Disjoint (Set.range γ) (Set.range δ)) :
    ∃ (j : FreeGroup (Fin k ⊕ Fin k) →* FundamentalGroup A (γ 1)) (σ s : ℤˣ)
      (P : Path (γ 1) (δ 1)),
      (fundamentalGroupMulEquivOfPath P).symm (circleClass δ) ^ (σ : ℤ) =
          j (surfaceRelator k) * circleClass γ ^ (s : ℤ) ∧
      ∀ (H : Type) [Group H] (f : FreeGroup (Fin k ⊕ Fin k) →* H) (c : H),
        ∃! Ψ : FundamentalGroup A (γ 1) →* H, Ψ.comp j = f ∧ Ψ (circleClass γ) = c := by
  obtain ⟨e, ε, -, hrep, -⟩ := hA.exists_standardGenerators (by omega : 0 < k + 2) (γ := ![γ, δ])
    (Fin.forall_fin_two.2 ⟨hγi, hδi⟩) (Fin.forall_fin_two.2 ⟨hγb, hδb⟩)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact hd
      · exact hd.symm) (γ 1)
  -- the generators in the group itself, up to inversion
  let ψ : PresentedGroup {boundedRelator k 2} ≃* FundamentalGroup A (γ 1) :=
    e.symm.trans (MulEquiv.inv' _).symm
  have hψ : ∀ w, ψ w = (unop (e.symm w))⁻¹ := fun w => rfl
  have hc : ∀ i : Fin 2, RepresentsLoop
      (ψ (PresentedGroup.of (Sum.inr i)) ^ ((-ε i : ℤˣ) : ℤ)) (![γ, δ] i) := fun i => by
    rw [hψ, inv_zpow', Units.val_neg, neg_neg]
    exact exists_zpow_representsLoop (ε i) (hrep i)
  -- the circle at the base point is the first generator itself
  obtain ⟨u, hu⟩ := isConj_iff.1 ((hc 0).isConj (representsLoop_circleClass γ))
  let φ := ψ.trans (MulAut.conj u)
  have hφ : φ (PresentedGroup.of (Sum.inr 0)) ^ ((-ε 0 : ℤˣ) : ℤ) = circleClass γ := by
    rw [← hu, ← map_zpow]
    change MulAut.conj u (ψ _) = _
    rw [map_zpow, MulAut.conj_apply]
  obtain ⟨P, hP⟩ : RepresentsLoop (φ (PresentedGroup.of (Sum.inr 1)) ^ ((-ε 1 : ℤˣ) : ℤ)) δ := by
    have h := (hc 1).conj u
    rw [← map_zpow]
    change RepresentsLoop (MulAut.conj u (ψ _)) δ
    rw [map_zpow, MulAut.conj_apply]
    exact h
  have hexp : boundedRelator k 2 = FreeGroup.map Sum.inl (surfaceRelator k) *
      FreeGroup.of (Sum.inr 0) * FreeGroup.of (Sum.inr 1) := by
    simp [boundedRelator, mul_assoc]
  have hrel₀ : φ (PresentedGroup.mk {boundedRelator k 2}
        (FreeGroup.map Sum.inl (surfaceRelator k))) *
      φ (PresentedGroup.of (Sum.inr 0)) * φ (PresentedGroup.of (Sum.inr 1)) = 1 := by
    rw [← map_mul, ← map_mul]
    refine (congrArg φ ?_).trans (map_one φ)
    rw [PresentedGroup.of, PresentedGroup.of, ← map_mul, ← map_mul, ← hexp]
    exact PresentedGroup.one_of_mem rfl
  let j := φ.toMonoidHom.comp
    ((PresentedGroup.mk {boundedRelator k 2}).comp (FreeGroup.map Sum.inl))
  refine ⟨j, ε 1, -ε 0, P, ?_, fun H _ f c => ?_⟩
  · rw [show circleClass δ = fundamentalGroupMulEquivOfPath P
      (φ (PresentedGroup.of (Sum.inr 1)) ^ ((-ε 1 : ℤˣ) : ℤ)) from hP.symm,
      MulEquiv.symm_apply_apply, ← hφ, ← zpow_mul, ← zpow_mul, Units.val_neg, Units.val_neg,
      neg_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_neg_one,
      neg_mul_neg, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
    exact inv_eq_of_mul_eq_one_left hrel₀
  · let v : (Fin k ⊕ Fin k) ⊕ Fin 2 → H := Sum.elim (fun a => f (FreeGroup.of a))
      ![c ^ ((-ε 0 : ℤˣ) : ℤ), (f (surfaceRelator k) * c ^ ((-ε 0 : ℤˣ) : ℤ))⁻¹]
    have hv : (FreeGroup.lift v).comp (FreeGroup.map Sum.inl) = f := by
      ext a
      simp [v]
    have hrel : ∀ r ∈ ({boundedRelator k 2} : Set (FreeGroup _)), FreeGroup.lift v r = 1 := by
      rintro r rfl
      rw [boundedRelator, map_mul, ← MonoidHom.comp_apply, hv]
      simp [v]
    refine ⟨(PresentedGroup.toGroup hrel).comp φ.symm.toMonoidHom, ⟨?_, ?_⟩,
      fun Ψ hΨ => ?_⟩
    · rw [← hv]
      ext a
      simpa [j, PresentedGroup.of] using PresentedGroup.toGroup.of hrel (x := Sum.inl a)
    · rw [← hφ, MonoidHom.comp_apply, map_zpow, map_zpow]
      simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, PresentedGroup.toGroup.of, v,
        Sum.elim_inr, Matrix.cons_val_zero]
      rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
    · have h0 : Ψ (φ (PresentedGroup.of (Sum.inr 0))) = c ^ ((-ε 0 : ℤˣ) : ℤ) := by
        rw [← hΨ.2, ← hφ, map_zpow, ← zpow_mul, ← Units.val_mul, Int.units_mul_self,
          Units.val_one, zpow_one]
      have hj : ∀ a, Ψ (φ (PresentedGroup.of (Sum.inl a))) = f (FreeGroup.of a) := fun a => by
        have := DFunLike.congr_fun hΨ.1 (FreeGroup.of a)
        simpa [j, PresentedGroup.of] using this
      suffices Ψ.comp φ.toMonoidHom = PresentedGroup.toGroup hrel by
        rw [← this, MonoidHom.comp_assoc]
        ext a
        simp
      refine PresentedGroup.ext fun i => ?_
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, PresentedGroup.toGroup.of]
      rcases i with a | i
      · exact hj a
      fin_cases i
      · exact h0
      -- the last generator is fixed by the relator
      have hone := congrArg Ψ hrel₀
      rw [map_one Ψ, map_mul Ψ, mul_eq_one_iff_eq_inv', map_mul Ψ, h0] at hone
      have hΨj : Ψ (φ (PresentedGroup.mk {boundedRelator k 2}
          (FreeGroup.map Sum.inl (surfaceRelator k)))) = f (surfaceRelator k) :=
        DFunLike.congr_fun hΨ.1 _
      rw [hΨj] at hone
      simpa [v] using hone

end FiniteTypeFoundations.SeparatingFrame
