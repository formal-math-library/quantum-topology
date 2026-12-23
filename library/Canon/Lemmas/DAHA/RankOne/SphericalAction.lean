/-
The spherical rank-one algebra acting on a module over the symmetric part of the quantum torus.
-/
import Canon.DAHA.RankOne.InducedModule
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.RankOne.ClassicalModule

/-!
# Actions of the spherical algebra on the module below the localisation

When the spherical algebra maps the image of a module in the localised nonsymmetric module into
itself and the module embeds there, the algebra acts on the module, its unit `e` as the identity;
at trivial parameters it contains the elements `e w e` for symmetric `w`, which act as `w`.

## Main results

* `DAHA.RankOne.exists_sphericalAlgebra_action`
* `DAHA.RankOne.ofTorus_mem_deformedAlgebra_one`
-/

open Skein LaurentPolynomial

noncomputable section

namespace DAHA.RankOne

/-- A subalgebra without unit that keeps an embedded subspace acts on it. -/
theorem exists_restrict_of_injective {R D M V : Type*} [CommRing R] [Ring D] [Algebra R D]
    [AddCommGroup M] [Module R M] [AddCommGroup V] [Module R V] [Module D V] [IsScalarTower R D V]
    (ι : M →ₗ[R] V) (hι : Function.Injective ι) (S : NonUnitalSubalgebra R D)
    (h : ∀ a ∈ S, ∀ x, ∃ y, a • ι x = ι y) :
    ∃ act : S →ₙₐ[R] Module.End R M, ∀ (a : S) x, ι (act a x) = (a : D) • ι x := by
  choose f hf using fun (a : S) (x : M) => h a.1 a.2 x
  let act₀ : S → Module.End R M := fun a =>
    { toFun := f a
      map_add' := fun x y => hι <| by rw [map_add ι, ← hf, ← hf, ← hf, map_add, smul_add]
      map_smul' := fun r x => hι <| by
        rw [RingHom.id_apply, map_smul, ← hf, ← hf, map_smul, smul_comm] }
  have hact : ∀ (a : S) x, ι (act₀ a x) = (a : D) • ι x := fun a x => (hf a x).symm
  exact ⟨{ toFun := act₀
           map_smul' := fun r a => LinearMap.ext fun x => hι <| by simp [hact, smul_assoc]
           map_zero' := LinearMap.ext fun x => hι <| by simp [hact]
           map_add' := fun a b => LinearMap.ext fun x => hι <| by simp [hact, add_smul]
           map_mul' := fun a b => LinearMap.ext fun x => hι <| by simp [hact, mul_smul] }, hact⟩

/-- An element `c • (1 + s)` with `c * 2 = 1` fixes the vectors that `s` fixes. -/
theorem smul_one_add_smul_eq_self {R D V : Type*} [CommRing R] [Ring D] [Algebra R D]
    [AddCommGroup V] [Module R V] [Module D V] [IsScalarTower R D V] {c : R} (hc : c * 2 = 1)
    {s : D} {v : V} (hs : s • v = v) : (c • (1 + s)) • v = v := by
  rw [smul_assoc, add_smul, one_smul, hs, ← two_smul R v, smul_smul, hc, one_smul]

/-- A product that passes an embedded element to another one. -/
theorem mul_mul_smul_eq {D V : Type*} [Ring D] [AddCommGroup V] [Module D V] {a b : D} {v w : V}
    (hv : a • v = v) (hb : b • v = w) (hw : a • w = w) : (a * b * a) • v = w := by
  rw [mul_assoc, mul_smul, mul_smul, hv, hb, hw]

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ}

/-- At trivial parameters the deformed algebra contains the quantum torus. -/
theorem ofTorus_mem_deformedAlgebra_one (w : QuantumTorus R q detForm) :
    toDifferenceAlgebra q (ofTorus q w) ∈ deformedAlgebra q 1 1 := by
  set D₁ := deformedAlgebra q 1 1
  have hT : toDifferenceAlgebra q (s q * Y q) ∈ D₁ := by
    have h : affineHeckeOperator q 1 1 = toDifferenceAlgebra q (s q * Y q) := by
      rw [affineHeckeOperator, inv_one, Units.val_one, sub_self, mul_zero, zero_smul, zero_smul,
        add_zero, map_zero, map_zero, one_smul]
      exact sub_eq_self.2 ((congrArg (· * _) (zero_mul _)).trans (zero_mul _))
    exact h ▸ Algebra.subset_adjoin (by simp)
  have hs : toDifferenceAlgebra q (s q) ∈ D₁ := Algebra.subset_adjoin (by simp)
  have hY : toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, 1))) ∈ D₁ := by
    have h := mul_mem hs hT
    rwa [← map_mul, ← mul_assoc, s_mul_s, one_mul, Y] at h
  have hYi : toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, -1))) ∈ D₁ := by
    have h := mul_mem hT hs
    rwa [← map_mul, Y, s_mul_ofTorus, mul_assoc, s_mul_s, mul_one, QuantumTorus.sigma_e,
      Prod.neg_mk, neg_zero] at h
  have hX : toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (1, 0))) ∈ D₁ :=
    Algebra.subset_adjoin (.inl rfl)
  have hXi : toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (-1, 0))) ∈ D₁ :=
    Algebra.subset_adjoin (.inr (.inl rfl))
  have hprod : ∀ u v : ℤ × ℤ, toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm u)) ∈ D₁ →
      toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm v)) ∈ D₁ →
      toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (u + v))) ∈ D₁ := by
    intro u v hu hv
    have h := D₁.smul_mem (mul_mem hu hv) ((q ^ (-detForm u v) : Rˣ) : R)
    rwa [← map_mul, ← map_mul, QuantumTorus.e_mul_e, map_smul, map_smul, smul_smul, ← Units.val_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul] at h
  have h0 : toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm ((0, 0) : ℤ × ℤ))) ∈ D₁ := by
    rw [Prod.mk_zero_zero, QuantumTorus.e_zero, map_one, map_one]
    exact one_mem _
  have hfst : ∀ n : ℤ,
      toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (n, 0))) ∈ D₁ := by
    intro n
    induction n using Int.induction_on with
    | zero => exact h0
    | succ n ih => simpa using hprod _ _ ih hX
    | pred n ih => simpa [sub_eq_add_neg] using hprod _ _ ih hXi
  have hsnd : ∀ n : ℤ,
      toDifferenceAlgebra q (ofTorus q (QuantumTorus.e q detForm (0, n))) ∈ D₁ := by
    intro n
    induction n using Int.induction_on with
    | zero => exact h0
    | succ n ih => simpa using hprod _ _ ih hY
    | pred n ih => simpa [sub_eq_add_neg] using hprod _ _ ih hYi
  refine Submodule.span_induction ?_ ?_ ?_ ?_
    (QuantumTorus.span_e (q := q) (ω := detForm) ▸ Submodule.mem_top : w ∈ _)
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    simpa using hprod _ _ (hfst a) (hsnd b)
  · simp
  · intro x y _ _ hx hy
    simpa using add_mem hx hy
  · intro r x _ hx
    simpa using D₁.smul_mem hx r

variable [Algebra ℚ R] {M : Type*} [AddCommGroup M] [Module R M]
  (ρ : QuantumTorus.symmetricSubalgebra q detForm →ₐ[R] Module.End R M)

/-- The idempotent fixes the image of the module, and `e w e` acts there as `w`. -/
theorem symmetrizer_smul_localizationMap_toInducedModule (m : M) :
    toDifferenceAlgebra q (symmetrizer q) •
        (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) m =
      (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) m := by
  have h : toDifferenceAlgebra q (symmetrizer q) =
      algebraMap ℚ R (1 / 2) • (1 + toDifferenceAlgebra q (s q)) := by
    rw [symmetrizer, map_smul, map_add, map_one]
  have hc : algebraMap ℚ R (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, div_mul_cancel₀ _ (two_ne_zero' ℚ), map_one]
  have hs : toDifferenceAlgebra q (s q) •
      (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) m =
      (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) m :=
    (smul_localizationMap_toInducedModule ρ 1 m).2
  have := smul_one_add_smul_eq_self (R := R) (D := DifferenceAlgebra R q)
    (V := LocalizedInducedModule ρ) hc hs
  rw [h]
  exact this

/-- The action of the spherical algebra on a module that it keeps inside the localisation. -/
theorem exists_sphericalAlgebra_action (hinj : Function.Injective
    ((localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ)))
    (t₁ t₂ : Rˣ)
    (h : ∀ a ∈ sphericalAlgebra q t₁ t₂, ∀ x, ∃ y,
      a • (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) x =
          (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) y) :
    ∃ act : sphericalAlgebra q t₁ t₂ →ₙₐ[R] Module.End R M,
      (∀ a x, (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) (act a x) =
        (a : DifferenceAlgebra R q) •
            (localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ) x) ∧
      (∃ he, act ⟨toDifferenceAlgebra q (symmetrizer q), he⟩ = 1) ∧
      (t₁ = 1 → t₂ = 1 → ∀ w : QuantumTorus.symmetricSubalgebra q detForm,
        ∃ hw, act ⟨toDifferenceAlgebra q (symmetrizer q * ofTorus q w * symmetrizer q), hw⟩ =
          ρ w) := by
  have key := exists_restrict_of_injective (R := R) (D := DifferenceAlgebra R q) (M := M)
    (V := LocalizedInducedModule ρ) ((localizationMap q (InducedModule ρ) ∘ₗ toInducedModule ρ))
        hinj (sphericalAlgebra q t₁ t₂) h
  obtain ⟨act, hact⟩ := key
  refine ⟨act, hact, ⟨⟨1, one_mem _, ?_⟩, ?_⟩, fun h₁ h₂ w =>
    ⟨⟨_, ?_, ((map_mul _ _ _).trans (congrArg (· * _) (map_mul _ _ _)))⟩, ?_⟩⟩
  · rw [mul_one, ← map_mul]
    refine congrArg _ ?_
    rw [symmetrizer, smul_mul_smul_comm, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one,
      s_mul_s, add_comm (s q) 1, ← two_smul R, smul_smul, ← map_ofNat (algebraMap ℚ R) 2,
      ← map_mul, ← map_mul]
    norm_num
  · exact LinearMap.ext fun x => hinj ((hact _ _).trans
      (symmetrizer_smul_localizationMap_toInducedModule ρ x))
  · subst h₁ h₂
    exact ofTorus_mem_deformedAlgebra_one _
  · refine LinearMap.ext fun x => hinj ((hact _ _).trans ?_)
    show toDifferenceAlgebra q (symmetrizer q * ofTorus q w * symmetrizer q) • _ = _
    rw [map_mul, map_mul]
    exact mul_mul_smul_eq (symmetrizer_smul_localizationMap_toInducedModule ρ x)
      (smul_localizationMap_toInducedModule ρ w x).1
          (symmetrizer_smul_localizationMap_toInducedModule ρ _)

end DAHA.RankOne

end
