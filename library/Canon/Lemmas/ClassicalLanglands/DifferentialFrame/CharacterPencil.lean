import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.PlaneConnection
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.TransverseCoefficients

/-!
# Pencils of characters

Let a module be transverse to all characters `a 0 • v 0 + a 1 • v 1` other than zero.  Then the
coefficient at zero has at least the dimension of the coefficient at `v 0`: the coefficients at
these characters are the fibres of a module with a connection over the plane.

## Main result

* `DifferentialFrame.WeightedCoordinates.rank_quotient_withValue_le`
-/

noncomputable section

universe u

open MvPolynomial TensorProduct

namespace DifferentialFrame.WeightedCoordinates

/-- A module that is finitely generated after a localization. -/
private theorem exists_finset_of_localization {R M N : Type*} (A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
    [IsScalarTower R A N] (x : R) [IsLocalization.Away x A] (f : M →ₗ[R] N)
    [IsLocalizedModule (.powers x) f] [Module.Finite A N] :
    ∃ s : Finset M, ∀ m : M, ∃ l : ℕ, x ^ l • m ∈ Submodule.span R (s : Set M) := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := A) (M := N)
  refine ⟨IsLocalizedModule.finsetIntegerMultiple (.powers x) f t, fun m => ?_⟩
  obtain ⟨c, hc⟩ := multiple_mem_span_of_mem_localization_span (.powers x) A (t : Set N) (f m)
    (ht ▸ trivial)
  rw [Submonoid.smul_def, ← map_smul] at hc
  obtain ⟨⟨_, l, rfl⟩, hl⟩ :=
    IsLocalizedModule.smul_mem_finsetIntegerMultiple_span (.powers x) f _ _ hc
  obtain ⟨_, l', rfl⟩ := c
  exact ⟨l + l', by rw [pow_add, mul_smul]; exact hl⟩

variable {D : Type*} {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Ring D] [Algebra k D]
  {n : ℕ} {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates k) {M : Type*} [AddCommGroup M]
  [Module D M] [Module k M] [IsScalarTower k D M]

/-- The general member of the pencil. -/
private def pencil (v : Fin 2 → Fin n → k) (i : Fin n) : MvPolynomial (Fin 2) k :=
  ∑ j, C (v j i) * X j

variable (M) in
/-- The values of the pencil, as a module over the plane. -/
private abbrev PencilModule (v : Fin 2 → Fin n → k) : Type _ :=
  MvPolynomial (Fin 2) k ⊗[k] M ⧸ ⨆ i, LinearMap.range (W.baseEnd M (pencil v) i)

/-- The values of the pencil are finitely generated away from the lines through the origin. -/
private theorem exists_finset_pencil [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k R]
    [Module ℚ M] [Module.Finite D M] (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    (v : Fin 2 → Fin n → k) (hv : ∀ j i, W.weight i ≠ 1 → v j i = 0)
    (h : ∀ a : Fin 2 → k, a ≠ 0 → (W.withValue (∑ j, a j • v j) fun i hi => by
      simp [hv _ i hi]).IsTransverse M) (c : Fin 2) :
    ∃ s : Finset (W.PencilModule M v), ∀ m : W.PencilModule M v, ∃ l : ℕ,
      (X c : MvPolynomial (Fin 2) k) ^ l • m ∈
        Submodule.span (MvPolynomial (Fin 2) k) (s : Set (W.PencilModule M v)) := by
  let S := MvPolynomial (Fin 2) k
  let A := Localization.Away (X c : S)
  let w (i : Fin n) : A := algebraMap S A (pencil v i)
  have hw (i) (hi : W.weight i ≠ 1) : w i = 0 := by simp [w, pencil, hv _ i hi]
  have : Algebra.FiniteType k A := .trans (S := S) inferInstance inferInstance
  have h1 : Module.Finite A (A ⊗[k] M ⧸ ⨆ i, LinearMap.range (W.baseEnd M w i)) := by
    refine W.finite_quotient_baseEnd hE hw fun φ => ?_
    let a (j : Fin 2) : k := φ (algebraMap S A (X j))
    have h1 : ∑ j, a j • v j = φ ∘ w := by
      ext i
      have h2 (c : k) : φ (algebraMap S A (C c)) = c := φ.commutes c
      simp [w, pencil, a, h2, mul_comm]
    have h2 (u : Fin n → k) (hu : ∑ j, a j • v j = u) (hu' : ∀ i, W.weight i ≠ 1 → u i = 0) :
        (W.withValue u hu').IsTransverse M := by
      subst hu
      exact h a fun h0 => ((IsLocalization.Away.algebraMap_isUnit (S := A) (X c : S)).map φ).ne_zero
        (congrFun h0 c)
    exact h2 _ h1 _
  let f : S ⊗[k] M →ₗ[S] A ⊗[k] M := AlgebraTensorModule.rTensor k M (Algebra.linearMap S A)
  have h2 : ⨆ i, LinearMap.range (W.baseEnd M w i) ≤
      (⨆ i, LinearMap.range (W.baseEnd M (pencil v) i)).localized' A (.powers (X c)) f := by
    rw [Submodule.localized'_eq_span]
    refine iSup_le fun i => ?_
    rintro _ ⟨z, rfl⟩
    induction z with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul a m =>
      have h2 : W.baseEnd M w i (a ⊗ₜ m) = a • f (W.baseEnd M (pencil v) i (1 ⊗ₜ m)) := by
        simp [f, baseEnd_tmul, smul_sub, smul_tmul', w, mul_comm]
      exact h2 ▸ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, Submodule.mem_iSup_of_mem i ⟨_, rfl⟩, rfl⟩)
  have h3 : Module.Finite A (A ⊗[k] M ⧸
      (⨆ i, LinearMap.range (W.baseEnd M (pencil v) i)).localized' A (.powers (X c)) f) :=
    Module.Finite.of_surjective (Submodule.factor h2) (Submodule.factor_surjective h2)
  exact exists_finset_of_localization A (X c) (Submodule.toLocalizedQuotient' A (.powers (X c)) f _)

private theorem operator_mul_sum_partner (d : Fin n → k) (i : Fin n) :
    W.operator i * ∑ l, d l • W.partner l = (∑ l, d l • W.partner l) * W.operator i + d i • 1 := by
  simp [Finset.mul_sum, Finset.sum_mul, operator_mul_partner, Finset.sum_add_distrib, smul_add]

/-- The derivations of the plane act on the values of the pencil. -/
private theorem exists_pencil_derivation (v : Fin 2 → Fin n → k) :
    ∃ δ : Fin 2 → W.PencilModule M v →+ W.PencilModule M v,
      ∀ j (r : MvPolynomial (Fin 2) k) m, δ j (r • m) = pderiv j r • m + r • δ j m := by
  let W₀ := W.withValue 0 fun _ _ => rfl
  let S := MvPolynomial (Fin 2) k
  let b (j : Fin 2) : D := ∑ l, v j l • W₀.partner l
  let δ (j : Fin 2) : S ⊗[k] M →ₗ[k] S ⊗[k] M :=
    (pderiv j : Derivation k S S).toLinearMap.rTensor M - (Algebra.lsmul k k M (b j)).lTensor S
  have hδ (j) (s : S) (m : M) : δ j (s ⊗ₜ m) = pderiv j s ⊗ₜ m - s ⊗ₜ (b j • m) := rfl
  have hb (j i) (m : M) : W₀.operator i • b j • m = b j • W₀.operator i • m + v j i • m := by
    rw [← mul_smul, W₀.operator_mul_sum_partner, add_smul, mul_smul, smul_assoc, one_smul]
  have hp (j i) : pderiv j (pencil v i) = C (v j i) := by
    fin_cases j <;> simp [pencil, pderiv_X]
  have h1 (j i) (z) : δ j (W.baseEnd M (pencil v) i z) = W.baseEnd M (pencil v) i (δ j z) := by
    induction z with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s m =>
      have h2 : s ⊗ₜ[k] (v j i • m) = (s * C (v j i)) ⊗ₜ m := by
        rw [← smul_tmul, smul_eq_C_mul, mul_comm]
      rw [hδ, map_sub, baseEnd_tmul, baseEnd_tmul, baseEnd_tmul, map_sub, hδ, hδ, hb, tmul_add, h2,
        Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, add_tmul]
      abel
  let U := ⨆ i, LinearMap.range (W.baseEnd M (pencil v) i)
  have h2 (j) (z) (hz : z ∈ U) : δ j z ∈ U := by
    induction hz using Submodule.iSup_induction' with
    | mem i z hz =>
      obtain ⟨z, rfl⟩ := hz
      exact h1 j i z ▸ Submodule.mem_iSup_of_mem i ⟨_, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  refine ⟨fun j => QuotientAddGroup.map U.toAddSubgroup U.toAddSubgroup (δ j).toAddMonoidHom (h2 j),
    fun j r m => ?_⟩
  obtain ⟨z, rfl⟩ := U.mkQ_surjective m
  have h3 : δ j (r • z) = pderiv j r • z + r • δ j z := by
    induction z with
    | zero => simp
    | add x y hx hy =>
      rw [smul_add, map_add, hx, hy, map_add, smul_add, smul_add]
      abel
    | tmul s m =>
      simp only [smul_tmul', hδ, smul_sub, smul_eq_mul, Derivation.leibniz, add_tmul,
        mul_comm s (pderiv j r)]
      abel
  exact (congrArg U.mkQ h3 :)

/-- The fibre of the pencil at a point. -/
private theorem exists_surjective_pencil (v : Fin 2 → Fin n → k)
    (hv : ∀ j i, W.weight i ≠ 1 → v j i = 0) :
    ∃ f : (W.PencilModule M v ⧸ RingHom.ker (eval (Pi.single 0 1 : Fin 2 → k)) •
        (⊤ : Submodule (MvPolynomial (Fin 2) k) (W.PencilModule M v))) →ₗ[k]
        M ⧸ ⨆ i, LinearMap.range ((W.withValue (v 0) (hv 0)).toEnd M i),
      Function.Surjective f := by
  let S := MvPolynomial (Fin 2) k
  let U := ⨆ i, LinearMap.range ((W.withValue (v 0) (hv 0)).toEnd M i)
  let e : S →+* k := eval (Pi.single 0 1)
  let _ : Module S (M ⧸ U) := Module.compHom _ e
  have hS (s : S) (m : M ⧸ U) : s • m = e s • m := rfl
  have : IsScalarTower k S (M ⧸ U) := ⟨fun c s m => by
    rw [hS, hS, smul_eval, mul_smul]⟩
  let g : S ⊗[k] M →ₗ[S] M ⧸ U := U.mkQ.liftBaseChange S
  have h1 : ⨆ i, LinearMap.range (W.baseEnd M (pencil v) i) ≤ LinearMap.ker g := by
    refine iSup_le fun i => ?_
    rintro _ ⟨z, rfl⟩
    induction z with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul s m =>
      have h2 : (W.withValue 0 fun _ _ => rfl).operator i • m - v 0 i • m ∈ U := by
        refine Submodule.mem_iSup_of_mem i ⟨m, ?_⟩
        refine (congrArg (· • m) (W.withValue_operator (hv 0) i)).trans ((sub_smul _ _ _).trans ?_)
        rw [algebraMap_smul]
      have h3 : eval (Pi.single 0 1) (pencil v i) = v 0 i := by simp [pencil]
      rw [LinearMap.mem_ker, baseEnd_tmul, map_sub]
      change e s • U.mkQ _ - e (pencil v i * s) • U.mkQ m = 0
      rw [map_mul, show e (pencil v i) = v 0 i from h3, mul_comm, mul_smul, ← smul_sub, ← map_smul,
        ← map_sub, (LinearMap.mem_ker (f := U.mkQ)).1 (U.ker_mkQ.ge h2), smul_zero]
  let g' : W.PencilModule M v →ₗ[S] M ⧸ U := Submodule.liftQ _ g h1
  have h2 : RingHom.ker e • (⊤ : Submodule S (W.PencilModule M v)) ≤ LinearMap.ker g' :=
    Submodule.smul_le.2 fun s hs m _ => by
      rw [LinearMap.mem_ker, map_smul, hS, hs, zero_smul]
  refine ⟨(Submodule.liftQ _ g' h2).restrictScalars k, fun m => ?_⟩
  obtain ⟨m, rfl⟩ := U.mkQ_surjective m
  exact ⟨Submodule.mkQ _ (Submodule.mkQ _ (1 ⊗ₜ m)), one_smul S (U.mkQ m)⟩

/-- The fibre of the pencil at the origin. -/
private theorem exists_surjective_origin (v : Fin 2 → Fin n → k) :
    ∃ f : (M ⧸ ⨆ i, LinearMap.range ((W.withValue 0 fun _ _ => rfl).toEnd M i)) →ₗ[k]
        (W.PencilModule M v ⧸ idealOfVars (Fin 2) k •
          (⊤ : Submodule (MvPolynomial (Fin 2) k) (W.PencilModule M v))),
      Function.Surjective f := by
  let S := MvPolynomial (Fin 2) k
  let V := idealOfVars (Fin 2) k • (⊤ : Submodule S (W.PencilModule M v))
  let U := ⨆ i, LinearMap.range (W.baseEnd M (pencil v) i)
  let q : S ⊗[k] M →ₗ[S] W.PencilModule M v ⧸ V := V.mkQ.comp U.mkQ
  have h1 (s : S) (hs : s ∈ idealOfVars (Fin 2) k) (m : M) : q (s ⊗ₜ m) = 0 := by
    have h2 : s ⊗ₜ[k] m = s • (1 ⊗ₜ m) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [h2, map_smul]
    exact (V.ker_mkQ.ge (Submodule.smul_mem_smul hs trivial : s • U.mkQ (1 ⊗ₜ m) ∈ V) :)
  let f : M →ₗ[k] W.PencilModule M v ⧸ V := (q.restrictScalars k).comp (TensorProduct.mk k S M 1)
  have h2 : ⨆ i, LinearMap.range ((W.withValue 0 fun _ _ => rfl).toEnd M i) ≤ LinearMap.ker f := by
    refine iSup_le fun i => ?_
    rintro _ ⟨m, rfl⟩
    have h2 : q (W.baseEnd M (pencil v) i (1 ⊗ₜ m)) = 0 := by
      have h3 : U.mkQ (W.baseEnd M (pencil v) i (1 ⊗ₜ m)) = 0 :=
        (LinearMap.mem_ker (f := U.mkQ)).1 (U.ker_mkQ.ge (Submodule.mem_iSup_of_mem i ⟨_, rfl⟩))
      exact (congrArg V.mkQ h3).trans (map_zero _)
    rw [baseEnd_tmul, map_sub, h1 (pencil v i * 1), sub_zero] at h2
    · exact h2
    · exact Ideal.mul_mem_right _ _ (sum_mem fun j _ =>
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  refine ⟨Submodule.liftQ _ f h2, fun m => ?_⟩
  obtain ⟨m, rfl⟩ := V.mkQ_surjective m
  obtain ⟨z, rfl⟩ := U.mkQ_surjective m
  change ∃ m, _ = q z
  induction z with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    exact ⟨x' + y', by rw [map_add, map_add, hx, hy]⟩
  | tmul s m =>
    have h3 : s - C (constantCoeff s) ∈ idealOfVars (Fin 2) k := by
      rw [← pow_one (idealOfVars (Fin 2) k), mem_pow_idealOfVars_iff']
      intro x hx
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hx
      simp [hx, constantCoeff_eq]
    refine ⟨Submodule.mkQ _ (constantCoeff s • m), ?_⟩
    have h4 := h1 _ h3 m
    rw [sub_tmul, map_sub, sub_eq_zero] at h4
    rw [h4, ← mul_one (C _), ← smul_eq_C_mul, smul_tmul]
    rfl

/-- **Pencils of characters**: if a module is transverse to all characters `a 0 • v 0 + a 1 • v 1`
other than zero, the coefficient at zero has at least the dimension of the coefficient at `v 0`. -/
theorem rank_quotient_withValue_le [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k R]
    [Module ℚ M] [Module.Finite D M] (hE : ⨆ μ, (W.eulerEnd M).eigenspace μ = ⊤)
    (v : Fin 2 → Fin n → k) (hv : ∀ j i, W.weight i ≠ 1 → v j i = 0)
    (h : ∀ a : Fin 2 → k, a ≠ 0 → (W.withValue (∑ j, a j • v j) fun i hi => by
      simp [hv _ i hi]).IsTransverse M) :
    Module.rank k (M ⧸ ⨆ i, LinearMap.range ((W.withValue (v 0) (hv 0)).toEnd M i)) ≤
      Module.rank k (M ⧸ ⨆ i, LinearMap.range ((W.withValue 0 fun _ _ => rfl).toEnd M i)) := by
  obtain ⟨δ, hδ⟩ := W.exists_pencil_derivation (M := M) v
  obtain ⟨f, hf⟩ := W.exists_surjective_pencil (M := M) v hv
  obtain ⟨g, hg⟩ := W.exists_surjective_origin (M := M) v
  exact Cardinal.lift_le.1 ((f.lift_rank_le_of_surjective hf).trans ((Cardinal.lift_le.2
    (rank_quotient_le hδ (W.exists_finset_pencil hE v hv h) _)).trans
      (g.lift_rank_le_of_surjective hg)))

end DifferentialFrame.WeightedCoordinates

end
