/-
Tests for the trigonometric r-matrices of Coxeter automorphisms.
-/
import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric.Sanity
import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric.Twisted
import Canon.Lemmas.Lie.TrigonometricRMatrix.TwistedSolution
import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterOrder
import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterTriple
import Canon.Lemmas.Lie.TwistedRMatrix.ExtendedDiagram
import Canon.Lemmas.Lie.TwistedRMatrix.SlThreeTwist
import Canon.Lemmas.Lie.TwistedRMatrix.SlTwoRotation
import Canon.Lemmas.Lie.TypeATwoRoots
import Canon.Lemmas.LieSuper.SlTrace.Simple

/-!
# Tests for `Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric.Twisted`

The Coxeter number is the order of the automorphism.  Three examples follow the definitions through.

* For the identity of the Dynkin diagram of any simple Lie algebra there is a Coxeter automorphism
  with the fixed subalgebra `H`; its simple weights are the simple roots and minus the highest root,
  its components of the Casimir tensor are those of the grading by heights, and the trigonometric
  r-matrix of a triple of the extended diagram is its r-matrix.
* The conjugation of `sl₂` by a diagonal matrix of order `n` is a Coxeter automorphism for `n = 2`
  alone.  The triple `α ↦ -α` has the extensions `c (e ↦ f)` with `c ≠ 0`, and for `c = 1` the
  r-matrix is written out.  The map `e ↦ f ↦ h` shows how the iterates enter.
* An outer automorphism of order six of `sl₃` is a Coxeter automorphism with a fixed subalgebra of
  dimension one and two simple weights of different lengths, so that its only triple is empty.  It
  lies on no entire family of automorphisms through the identity, and its r-matrix is not equivalent
  to that of any triple of the extended diagram.  The identity and the negative transpose are no
  Coxeter automorphisms.

In general a Coxeter automorphism has the least order in its class, an extension carries the
subalgebra of `Γ₁` onto that of `Γ₂`, is known from its values in degree one and comes from a choice
of vectors, the components add up to the Casimir tensor and lie in `g_j ⊗ g_{-j}`, and the r-matrix
is a nondegenerate trigonometric solution on which a shift by `2 π i` acts by the Coxeter
automorphism in the first leg.
-/

noncomputable section

open Module TensorProduct LieModule LieAlgebra LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeld
open FurtherNotions.InnerExample

namespace FurtherNotions.TwistedSanity

/-! ### Coxeter automorphisms -/

section General

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g}

/-- A power of an automorphism respects brackets. -/
theorem pow_lie (C : g ≃ₗ⁅ℂ⁆ g) (k : ℕ) (x y : g) :
    ((C : g →ₗ[ℂ] g) ^ k) ⁅x, y⁆ = ⁅((C : g →ₗ[ℂ] g) ^ k) x, ((C : g →ₗ[ℂ] g) ^ k) y⁆ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', End.mul_apply, ih]
    exact LieEquiv.map_lie C _ _

/-- The Coxeter number is the order: a power of a Coxeter automorphism is the identity exactly when
the Coxeter number divides the exponent. -/
theorem pow_eq_one_iff [Nontrivial g] (hC : IsCoxeterAutomorphism C h H) (k : ℕ) :
    (C : g →ₗ[ℂ] g) ^ k = 1 ↔ h ∣ k := by
  have hω := Complex.isPrimitiveRoot_exp h hC.ne_zero
  set ω := Complex.exp (2 * Real.pi * Complex.I / h)
  constructor
  · intro hk
    obtain ⟨x, hx, hx0⟩ : ∃ x, C x = ω • x ∧ x ≠ 0 := by
      by_contra! h0
      have hbot : LieSubalgebra.lieSpan ℂ g {x | C x = ω • x} ≤ ⊥ :=
        LieSubalgebra.lieSpan_le.2 fun x hx ↦ (LieSubalgebra.mem_bot x).2 (h0 x hx)
      rw [hC.lieSpan_eq_top] at hbot
      obtain ⟨x, hx⟩ := exists_ne (0 : g)
      exact hx ((LieSubalgebra.mem_bot x).1 (hbot (LieSubalgebra.mem_top x)))
    have hp := pow_apply_of_eq_smul hx k
    rw [hk, End.one_apply, eq_comm] at hp
    refine hω.dvd_of_pow_eq_one k ?_
    exact smul_left_injective ℂ hx0 (by simpa using hp)
  · rintro ⟨q, rfl⟩
    rw [pow_mul]
    suffices hone : (C : g →ₗ[ℂ] g) ^ h = 1 by rw [hone, one_pow]
    refine LinearMap.ext fun x ↦ ?_
    have hx : x ∈ LieSubalgebra.lieSpan ℂ g {x | C x = ω • x} :=
      hC.lieSpan_eq_top ▸ LieSubalgebra.mem_top x
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx => rw [pow_apply_of_eq_smul hx, hω.pow_eq_one, one_smul]; rfl
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, map_add]
    | smul a x _ hx => rw [map_smul, hx, map_smul]
    | lie x y _ _ hx hy => rw [pow_lie, hx, hy]; rfl

/-- For a simple Lie algebra this is the source's definition: the fixed points commute, and the
order is least among the automorphisms with commuting fixed points that differ from the given one by
an inner automorphism. -/
theorem isCoxeterAutomorphism_iff_least_order [FiniteDimensional ℂ g] [IsSimple ℂ g] :
    IsCoxeterAutomorphism C h H ↔
      h ≠ 0 ∧ (C : g →ₗ[ℂ] g) ^ h = 1 ∧ (∀ x, x ∈ H ↔ C x = x) ∧ (∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) ∧
        ∀ (C' : g ≃ₗ⁅ℂ⁆ g) (N : ℕ), N ≠ 0 → (C' : g →ₗ[ℂ] g) ^ N = 1 →
          (∀ x y, C' x = x → C' y = y → ⁅x, y⁆ = 0) →
            (∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g, (∀ x, φ 0 x = x) ∧
              (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u ↦ ξ (φ u x)) ∧
                ∀ x, C' x = φ 1 (C x)) → h ≤ N :=
  isCoxeterAutomorphism_iff

/-- The dimension is the Coxeter number times that of the fixed subalgebra, plus the rank. -/
theorem finrank_eq [FiniteDimensional ℂ g] [IsSimple ℂ g] (hC : IsCoxeterAutomorphism C h H) :
    finrank ℂ g = h * finrank ℂ H + LieAlgebra.rank ℂ g :=
  hC.finrank_eq

/-- The vectors of a degree and a weight. -/
theorem mem_coxeterWeightSpace {j : ℤ} {γ : Dual ℂ H} {x : g} :
    x ∈ coxeterWeightSpace C h H j γ ↔
      C x = Complex.exp (2 * Real.pi * Complex.I * j / h) • x ∧
        ∀ a : H, ⁅(a : g), x⁆ = γ a • x := by
  rw [coxeterWeightSpace, Submodule.mem_inf, End.mem_eigenspace_iff, Submodule.mem_iInf]
  exact and_congr Iff.rfl (forall_congr' fun a ↦ End.mem_eigenspace_iff)

end General

/-! ### Triples -/

section Extension

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g}
  {hC : IsCoxeterAutomorphism C h H}
  {T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H)}
  {θ θ' : End ℂ g}

/-- The extension carries the subalgebra of the first set onto the subalgebra of the second. -/
theorem map_simpleSubalgebra (hθ : IsTripleExtension T θ) :
    (simpleSubalgebra T.source).toSubmodule.map θ = (simpleSubalgebra T.target).toSubmodule := by
  have hle : ∀ x ∈ simpleSubalgebra T.source, θ x ∈ simpleSubalgebra T.target := fun x hx ↦ by
    rw [simpleSubalgebra] at hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      obtain ⟨γ, hγ, hx⟩ := Set.mem_iUnion₂.1 hx
      exact LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.2 ⟨_, (T.map ⟨γ, hγ⟩).2,
        hθ.map_simple ⟨γ, hγ⟩ ▸ Submodule.mem_map_of_mem hx⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact (simpleSubalgebra T.target).smul_mem a hx
    | lie x y hx' hy' hx hy =>
      rw [hθ.map_lie x hx' y hy']
      exact (simpleSubalgebra T.target).lie_mem hx hy
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 hle) fun y hy ↦ ?_
  change y ∈ LieSubalgebra.lieSpan ℂ g _ at hy
  induction hy using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    obtain ⟨δ, hδ, hy⟩ := Set.mem_iUnion₂.1 hy
    obtain ⟨γ, hγ⟩ := T.map.surjective ⟨δ, hδ⟩
    obtain rfl : (T.map γ : simpleWeights hC) = δ := congrArg Subtype.val hγ
    rw [SetLike.mem_coe, ← hθ.map_simple γ] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.2 ⟨γ, γ.2, hx⟩), rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx
  | lie x y _ _ hx hy =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨⁅x, y⁆, (simpleSubalgebra T.source).lie_mem hx hy, hθ.map_lie x hx y hy⟩

/-- The vectors of a degree and a weight span the Lie algebra. -/
theorem iSup_coxeterWeightSpace (hC : IsCoxeterAutomorphism C h H) :
    ⨆ (j : ℤ) (γ : Dual ℂ H), coxeterWeightSpace C h H j γ = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  refine hC.isPrincipalGrading.induction_loopWeight (zero_mem _) (fun _ _ ↦ add_mem)
    (fun t _ j x hx ↦ ?_) x
  refine Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem
    (killingForm ℂ g t ∘ₗ H.toSubmodule.subtype) ?_)
  rwa [coxeterWeightSpace_eq (t := t) fun k ↦ rfl]

/-- The space of a degree and a weight lies in the subalgebra of `Γ₁` or meets it in zero alone. -/
theorem le_simpleSubalgebra_or_inf_eq_bot
    (T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H)) (j : ℤ)
    (γ : Dual ℂ H) :
    coxeterWeightSpace C h H j γ ≤ (simpleSubalgebra T.source).toSubmodule ∨
      coxeterWeightSpace C h H j γ ⊓ (simpleSubalgebra T.source).toSubmodule = ⊥ := by
  have hV := hC.isPrincipalGrading
  have := hC.finite_simpleWeights
  have := hC.nonempty_simpleWeights
  have := Fintype.ofFinite (simpleWeights hC)
  obtain ⟨δ, hδ, hlab⟩ := hC.exists_labelling
  obtain ⟨l, hl⟩ := T.exists_notMem_source
  obtain ⟨t, ht, htγ⟩ := hV.exists_killingForm_eq γ
  rw [or_iff_not_imp_right, simpleSubalgebra_eq hδ, coxeterWeightSpace_eq htγ, ← ne_eq,
    Submodule.ne_bot_iff]
  rintro ⟨x, ⟨hx, hxS⟩, hx0⟩
  exact hV.loopWeight_le_labelSpan hlab hl hxS ht hx hx0

/-- An extension is zero on the vectors of a degree and a weight outside the subalgebra. -/
theorem apply_eq_zero (hθ : IsTripleExtension T θ) {j : ℤ} {γ : Dual ℂ H} {x : g}
    (hx : x ∈ coxeterWeightSpace C h H j γ) (hxS : x ∉ simpleSubalgebra T.source) : θ x = 0 :=
  hθ.map_eq_zero j γ
    ((le_simpleSubalgebra_or_inf_eq_bot T j γ).resolve_left fun hle ↦ hxS (hle hx)) x hx

/-- An extension is known from its values in degree one. -/
theorem eq_of_eq_on_simple (hθ : IsTripleExtension T θ) (hθ' : IsTripleExtension T θ')
    (h1 : ∀ γ ∈ T.source, ∀ x ∈ coxeterWeightSpace C h H 1 γ, θ x = θ' x) : θ = θ' := by
  have hS : ∀ x ∈ simpleSubalgebra T.source, θ x = θ' x := fun x hx ↦ by
    rw [simpleSubalgebra] at hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      obtain ⟨γ, hγ, hx⟩ := Set.mem_iUnion₂.1 hx
      exact h1 γ hγ x hx
    | zero => rw [map_zero, map_zero]
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, hx]
    | lie x y hx' hy' hx hy => rw [hθ.map_lie x hx' y hy', hθ'.map_lie x hx' y hy', hx, hy]
  have hle : ⨆ (j : ℤ) (γ : Dual ℂ H), coxeterWeightSpace C h H j γ ≤ LinearMap.eqLocus θ θ' := by
    refine iSup₂_le fun j γ y hy ↦ ?_
    by_cases hyS : y ∈ simpleSubalgebra T.source
    · exact hS y hyS
    · exact (apply_eq_zero hθ hy hyS).trans (apply_eq_zero hθ' hy hyS).symm
  exact LinearMap.ext fun x ↦ hle (iSup_coxeterWeightSpace hC ▸ Submodule.mem_top)

/-- The orbits of a triple end. -/
theorem wellFounded_map {V ι : Type*} [AddCommGroup V] [Module ℂ V] {B : LinearMap.BilinForm ℂ V}
    {α : ι → V} (T : BelavinDrinfeldTriple B α) :
    WellFounded fun δ γ : ι ↦ ∃ hγ : γ ∈ T.source, (T.map ⟨γ, hγ⟩ : ι) = δ := by
  have hout : ∀ γ ∉ T.source, Acc (fun δ γ : ι ↦ ∃ hγ : γ ∈ T.source, (T.map ⟨γ, hγ⟩ : ι) = δ) γ :=
    fun γ hγ ↦ ⟨γ, fun δ hδ ↦ absurd hδ.1 hγ⟩
  refine ⟨fun γ ↦ ?_⟩
  by_cases hγ : γ ∈ T.source
  swap
  · exact hout γ hγ
  obtain ⟨k, c, hc0, hc, hlast⟩ := T.nilpotent ⟨γ, hγ⟩
  have key : ∀ j : Fin (k + 1), Acc (fun δ γ : ι ↦ ∃ hγ : γ ∈ T.source, (T.map ⟨γ, hγ⟩ : ι) = δ)
      (c j : ι) := by
    refine Fin.reverseInduction ⟨_, ?_⟩ fun j hj ↦ ⟨_, ?_⟩
    · rintro δ ⟨_, rfl⟩
      exact hout _ hlast
    · rintro δ ⟨_, rfl⟩
      exact (hc j).symm ▸ hj
  simpa [hc0] using key 0

/-- A family with prescribed steps against the arrows of a triple. -/
theorem exists_family {V ι : Type*} [AddCommGroup V] [Module ℂ V] {B : LinearMap.BilinForm ℂ V}
    {α : ι → V} (T : BelavinDrinfeldTriple B α) {X : ι → Type*} (x : ∀ i, X i)
    (f : ∀ γ : T.source, X (T.map γ) → X γ) :
    ∃ e : ∀ i, X i, ∀ γ : T.source, e γ = f γ (e (T.map γ)) := by
  classical
  refine ⟨(wellFounded_map T).fix fun i ih ↦
    if hi : i ∈ T.source then f ⟨i, hi⟩ (ih _ ⟨hi, rfl⟩) else x i, fun γ ↦ ?_⟩
  rw [WellFounded.fix_eq, dif_pos γ.2]

/-- Every extension comes from a choice of nonzero vectors of degree one: it sends that of a label
to that of its image. -/
theorem exists_vectors (hθ : IsTripleExtension T θ) :
    ∃ e : simpleWeights hC → g,
      (∀ γ : simpleWeights hC, e γ ∈ coxeterWeightSpace C h H 1 γ ∧ e γ ≠ 0) ∧
      ∀ γ : T.source, θ (e γ) = e (T.map γ) := by
  have hpre : ∀ (γ : T.source) (y : g), y ∈ coxeterWeightSpace C h H 1 (T.map γ) →
      ∃ x ∈ coxeterWeightSpace C h H 1 γ, θ x = y := fun γ y hy ↦ by
    rw [← hθ.map_simple γ] at hy
    exact hy
  choose pre hpre hpreθ using hpre
  choose v hv hv0 using fun γ : simpleWeights hC ↦ Submodule.exists_mem_ne_zero_of_ne_bot γ.2
  obtain ⟨e, he⟩ := exists_family T
    (X := fun γ ↦ {x : g // x ∈ coxeterWeightSpace C h H 1 γ ∧ x ≠ 0})
    (fun γ ↦ ⟨v γ, hv γ, hv0 γ⟩) fun γ y ↦ ⟨pre γ y.1 y.2.1, hpre _ _ _, fun h0 ↦
      y.2.2 (by rw [← hpreθ γ _ y.2.1, h0, map_zero])⟩
  refine ⟨fun γ ↦ (e γ).1, fun γ ↦ (e γ).2, fun γ ↦ ?_⟩
  dsimp only
  rw [he γ, hpreθ]

/-- The zero map extends the triple without labels alone. -/
theorem isTripleExtension_zero_iff : IsTripleExtension T 0 ↔ T.source = ∅ := by
  constructor
  · refine fun hθ ↦ Finset.eq_empty_of_forall_notMem fun γ hγ ↦ (T.map ⟨γ, hγ⟩ : _).1.2 ?_
    rw [← hθ.map_simple ⟨γ, hγ⟩, Submodule.map_zero]
  · intro hT
    have hmem := Finset.eq_empty_iff_forall_notMem.1 hT
    exact ⟨fun γ ↦ absurd γ.2 (hmem _), fun x _ y _ ↦ by simp,
      fun _ _ _ _ _ ↦ rfl⟩

end Extension

/-! ### The components of the Casimir tensor -/

section Component

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ}
  {B : LinearMap.BilinForm ℂ g}

/-- When the Casimir tensor is a sum of tensors of eigenvectors, its component of a degree is the
sum of the terms of that degree. -/
theorem coxeterComponent_eq_sum (hh : h ≠ 0) {ι : Type*} (s : Finset ι) (x y : ι → g) (m : ι → ℤ)
    (ht : casimirTensor B = ∑ i ∈ s, x i ⊗ₜ[ℂ] y i)
    (hx : ∀ i ∈ s, C (x i) = Complex.exp (2 * Real.pi * Complex.I * m i / h) • x i) (j : ℤ) :
    coxeterComponent B C h j = ∑ i ∈ s, if (h : ℤ) ∣ m i - j then x i ⊗ₜ[ℂ] y i else 0 := by
  rw [coxeterComponent, ht, mean_rTensor hh s x y m hx]

/-- The components add up to the Casimir tensor. -/
theorem sum_coxeterComponent (hh : h ≠ 0) :
    ∑ j ∈ Finset.range h, coxeterComponent B C h j = casimirTensor B := by
  have hζ := Complex.isPrimitiveRoot_exp h hh
  simp only [coxeterComponent]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (Nat.pos_of_ne_zero hh)) fun k hk hk0 ↦ ?_]
  · simp [hh, Module.End.one_eq_id]
  · rw [Finset.mem_range] at hk
    set ζ := Complex.exp (2 * Real.pi * Complex.I / h) with hζdef
    have hterm : ∀ j : ℕ, Complex.exp (-(2 * Real.pi * Complex.I * (j : ℤ) * k / h)) =
        (ζ⁻¹ ^ k) ^ j := fun j ↦ by
      rw [hζdef, ← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have h1 : ζ⁻¹ ^ k ≠ 1 := fun e ↦ hk0 <| Nat.eq_zero_of_dvd_of_lt
      (hζ.inv.dvd_of_pow_eq_one k e) hk
    have h2 : (ζ⁻¹ ^ k) ^ h = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.inv.pow_eq_one, one_pow]
    have h3 := geom_sum_mul (ζ⁻¹ ^ k) h
    rw [h2, sub_self, mul_eq_zero] at h3
    simp only [hterm]
    rw [h3.resolve_right (sub_ne_zero.2 h1), zero_smul]

/-- The first leg of the component of degree `j` has degree `j`. -/
theorem rTensor_coxeterComponent (hh : h ≠ 0) (hC : (C : g →ₗ[ℂ] g) ^ h = 1) (j : ℤ) :
    (C : g →ₗ[ℂ] g).rTensor g (coxeterComponent B C h j) =
      Complex.exp (2 * Real.pi * Complex.I * j / h) • coxeterComponent B C h j := by
  set f : ℕ → g ⊗[ℂ] g := fun k ↦ Complex.exp (-(2 * Real.pi * Complex.I * j * k / h)) •
    ((C : g →ₗ[ℂ] g) ^ k).rTensor g (casimirTensor B) with hf
  have hstep : ∀ k : ℕ, (C : g →ₗ[ℂ] g).rTensor g (f k) =
      Complex.exp (2 * Real.pi * Complex.I * j / h) • f (k + 1) := fun k ↦ by
    simp only [hf]
    rw [map_smul, smul_smul, ← Complex.exp_add, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
      pow_succ', Module.End.mul_eq_comp]
    congr 2
    push_cast
    ring
  have hper : f h = f 0 := by
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * j * h / h)) = 1 := by
      rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 hh), Complex.exp_neg, mul_comm,
        Complex.exp_int_mul_two_pi_mul_I, inv_one]
    simp only [hf, hC, hexp]
    simp
  have hsum := (Finset.sum_range_succ' f h).symm.trans (Finset.sum_range_succ f h)
  rw [hper, add_left_inj] at hsum
  rw [coxeterComponent, map_smul, map_sum, smul_comm]
  exact congrArg _ ((Finset.sum_congr rfl fun k _ ↦ hstep k).trans
    (by rw [← Finset.smul_sum, hsum]))

/-- The flip of the component of degree `j` is the component of degree `-j`. -/
theorem comm_coxeterComponent (hB : B.Nondegenerate) (hB_symm : B.IsSymm) (hh : h ≠ 0)
    (hC : (C : g →ₗ[ℂ] g) ^ h = 1) (hBC : ∀ x y, B (C x) (C y) = B x y) [IsKilling ℂ g] (j : ℤ) :
    TensorProduct.comm ℂ g g (coxeterComponent B C h j) = coxeterComponent B C h (-j) := by
  have hV := isPeriodicGrading_coxeterDegree hh hC hBC
  have hbij : Function.Bijective B := (LinearMap.BilinForm.toDual B hB).bijective
  refine (LinearMap.BilinForm.tensorOperator_bijective hbij).injective
    (LinearMap.ext fun x ↦ hbij.1 (LinearMap.ext fun y ↦ ?_))
  rw [tensorOperator_comm_coxeterComponent hV hB hB_symm, hV.form_gradingProj hB,
    ← tensorOperator_comm_coxeterComponent hV hB hB_symm, hB_symm.eq x,
    LinearMap.BilinForm.apply_tensorOperator_comm hB_symm, hB_symm.eq y]

/-- The second leg of the component of degree `j` has degree `-j`. -/
theorem lTensor_coxeterComponent (hB : B.Nondegenerate) (hB_symm : B.IsSymm) (hh : h ≠ 0)
    (hC : (C : g →ₗ[ℂ] g) ^ h = 1) (hBC : ∀ x y, B (C x) (C y) = B x y) [IsKilling ℂ g] (j : ℤ) :
    (C : g →ₗ[ℂ] g).lTensor g (coxeterComponent B C h j) =
      Complex.exp (-(2 * Real.pi * Complex.I * j / h)) • coxeterComponent B C h j := by
  have h1 := rTensor_coxeterComponent (B := B) hh hC (-j)
  refine (TensorProduct.comm ℂ g g).injective ?_
  rw [map_smul, comm_coxeterComponent hB hB_symm hh hC hBC, ← LinearMap.rTensor_comm,
    comm_coxeterComponent hB hB_symm hh hC hBC, h1, Int.cast_neg, mul_neg, neg_div]

end Component

/-! ### The solutions -/

section Solution

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g}

/-- Every triple of simple weights has an extension. -/
theorem exists_isTripleExtension (hB : B.Nondegenerate) (hB_inv : B.lieInvariant g)
    (hC : IsCoxeterAutomorphism C h H)
    (T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H)) :
    ∃ θ, IsTripleExtension T θ :=
  hC.exists_isTripleExtension hB hB_inv T

/-- For the data of the source the r-matrix is a nondegenerate trigonometric solution. -/
theorem coxeterRMatrix_isSolution (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g) {hC : IsCoxeterAutomorphism C h H}
    {T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H)}
    {θ : End ℂ g} {r₀ : H ⊗[ℂ] H} (hθ : IsTripleExtension T θ) (hr₀ : IsCompatibleCartanPart T r₀) :
    IsDifferenceYangBaxterSolution (coxeterRMatrix B C h θ r₀) Set.univ ∧
      IsNondegenerateOn (coxeterRMatrix B C h θ r₀) Set.univ ∧
      IsTrigonometric (coxeterRMatrix B C h θ r₀) :=
  hC.isSolution hB hB_inv hB_symm hθ hr₀

end Solution

section Monodromy

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g}
  {hC : IsCoxeterAutomorphism C h H}
  {T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H)}
  {θ : End ℂ g} {r₀ : H ⊗[ℂ] H}

/-- A shift by `2 π i` acts on the r-matrix by the Coxeter automorphism in the first leg. -/
theorem coxeterRMatrix_add_two_pi_mul_I (hB : B.Nondegenerate) (hs : B.IsSymm)
    (hi : B.lieInvariant g) (hθ : IsTripleExtension T θ) (hr₀ : IsCompatibleCartanPart T r₀)
    (u : ℂ) :
    coxeterRMatrix B C h θ r₀ (u + 2 * Real.pi * Complex.I) =
      LinearMap.rTensor g (C : g →ₗ[ℂ] g) (coxeterRMatrix B C h θ r₀ u) := by
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hi
  obtain ⟨M, θ', hM0, hM, hθ', hθC, hF⟩ := hC.exists_isGradedStep hB hi hs hθ hr₀
  have hF := (hF.isLoopCayley (IsKilling.killingForm_nondegenerate ℂ g)
    ⟨LieModule.traceForm_comm ℂ g g⟩ (LieModule.traceForm_lieInvariant ℂ g g)).smul c
  rw [show c • killingForm ℂ g = B from LinearMap.ext₂ fun x y ↦ by
    simpa using (hBκ x y).symm] at hF
  refine (FurtherTheorems.TwistedTrigonometric.add_eq_rTensor hF hB fun u ↦
    tensorOperator_comm_coxeterRMatrix hF.grading hB hs (fun x hx ↦ (hC.mem_iff x).1 hx) hθ' hθC
      hM0 hM r₀ u).1 _ _ Complex.exp_two_pi_mul_I (fun n x hx ↦ ?_) u
  refine (Module.End.mem_eigenspace_iff.1 hx).trans (congrArg (· • x) ?_)
  rw [loopExp, ← Complex.exp_int_mul]
  ring_nf

end Monodromy

/-! ### The identity of the Dynkin diagram -/

section Link

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]

/-- For the identity of the Dynkin diagram there is a Coxeter automorphism that fixes the Cartan
subalgebra; its simple weights are the simple roots and minus the highest root, and the
trigonometric r-matrix of every triple of the extended diagram is one of its r-matrices. -/
theorem exists_isCoxeterAutomorphism_extendedSimpleRoot (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g) (b : (IsKilling.rootSystem H).Base) (θ : H.root)
    (hθ : ∀ β : H.root, b.height β ≤ b.height θ) :
    ∃ (C : g ≃ₗ⁅ℂ⁆ g) (hC : IsCoxeterAutomorphism C ((b.height θ).toNat + 1) H),
      simpleWeights hC = Set.range (extendedSimpleRoot b θ hθ) ∧
      ∀ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (E F : Option b.support → g) (e : Dual ℂ H → g) ϑ (r₀ : H ⊗[ℂ] H),
        IsNormalisedRootVectors B H e → IsTripleIsomorphism T E F ϑ → IsCompatibleCartanPart T r₀ →
        ∃ (T' : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H))
            (θ' : End ℂ g),
          IsTripleExtension T' θ' ∧ IsCompatibleCartanPart T' r₀ ∧
            coxeterRMatrix B C ((b.height θ).toNat + 1) θ' r₀ = trigonometricRMatrix T e ϑ r₀ := by
  obtain ⟨C, hC⟩ := exists_lieEquiv_heightPart b θ
  exact ⟨C, isCoxeterAutomorphism_of_heightPart hθ hC, simpleWeights_eq_range hθ hC,
    fun T E F e ϑ r₀ he hϑ hr₀ ↦ ⟨_, exists_coxeterRMatrix_eq_trigonometricRMatrix hC he hϑ.2.2.1 hϑ
      hB_symm hB_inv hB hr₀⟩⟩

end Link

/-! ### The Lie algebra `sl₂` -/

section Sl2

open LieAlgebra.BelavinDrinfeld LieAlgebra.BelavinDrinfeld.TrigonometricSanity SpecialLinear
  Sl2Chevalley

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The two roots differ. -/
theorem neg_root_ne : (-root₂ : Dual ℂ (cartan ℂ)) ≠ root₂ := fun h ↦ by
  have h1 := LinearMap.congr_fun h (hCartan ℂ)
  rw [LinearMap.neg_apply, root₂_hCartan] at h1
  norm_num at h1

/-- A vector has a weight as soon as `h` acts by the value of the weight. -/
theorem forall_lie_eq_iff (γ : Dual ℂ (cartan ℂ)) (x : g₂) :
    (∀ a : cartan ℂ, ⁅(a : g₂), x⁆ = γ a • x) ↔ ⁅h ℂ, x⁆ = γ (hCartan ℂ) • x := by
  refine ⟨fun H ↦ H (hCartan ℂ), fun H a ↦ ?_⟩
  rw [eq_smul_hCartan ℂ a, map_smul, smul_eq_mul, mul_smul, ← H, SetLike.val_smul, smul_lie]
  rfl

/-- A number below `n` is known from its remainder. -/
theorem dvd_sub_iff {n j i : ℕ} (hj : j < n) (hi : i < n) : (n : ℤ) ∣ (i : ℤ) - j ↔ j = i := by
  refine ⟨fun hd ↦ ?_, fun h ↦ by simp [h]⟩
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- The components of the Casimir tensor. -/
theorem coxeterComponent_rotation {n : ℕ} (hn : n ≠ 0) (j : ℤ) :
    coxeterComponent (traceForm ℂ) (rotation n) n j =
      (if (n : ℤ) ∣ 1 - j then e ℂ ⊗ₜ[ℂ] f ℂ else 0) +
        (if (n : ℤ) ∣ -1 - j then f ℂ ⊗ₜ[ℂ] e ℂ else 0) +
        if (n : ℤ) ∣ 0 - j then (2⁻¹ : ℂ) • (h ℂ ⊗ₜ[ℂ] h ℂ) else 0 :=
  mean_rotation hn j

/-- The map in one leg of the components. -/
theorem shift_coxeterComponent {n : ℕ} (hn : n ≠ 0) (j : ℤ) :
    shift.lTensor g₂ (coxeterComponent (traceForm ℂ) (rotation n) n j) =
        (if (n : ℤ) ∣ -1 - j then f ℂ ⊗ₜ[ℂ] f ℂ else 0) ∧
      shift.rTensor g₂ (coxeterComponent (traceForm ℂ) (rotation n) n j) =
        if (n : ℤ) ∣ 1 - j then f ℂ ⊗ₜ[ℂ] f ℂ else 0 := by
  rw [coxeterComponent_rotation hn]
  constructor <;> split_ifs <;> simp [shift_values]

/-- The r-matrix of the conjugation of order `n` and the map `e ↦ f`. -/
theorem coxeterRMatrix_rotation {n : ℕ} (hn : 2 ≤ n) (u : ℂ) :
    coxeterRMatrix (traceForm ℂ) (rotation n) n shift cartanPart u =
      (4⁻¹ : ℂ) • hh +
        (Complex.exp u - 1)⁻¹ • ((2⁻¹ : ℂ) • hh + Complex.exp (u / n) • (e ℂ ⊗ₜ[ℂ] f ℂ) +
          Complex.exp ((n - 1 : ℕ) * u / n) • (f ℂ ⊗ₜ[ℂ] e ℂ)) +
        (Complex.exp (-(u / n)) - Complex.exp (u / n)) • (f ℂ ⊗ₜ[ℂ] f ℂ) := by
  have h0 : n ≠ 0 := by omega
  have h1 : ∀ j < n, ((n : ℤ) ∣ 1 - j ↔ j = 1) := fun j hj ↦ by
    exact_mod_cast dvd_sub_iff hj (i := 1) (by omega)
  have h2 : ∀ j < n, ((n : ℤ) ∣ -1 - j ↔ j = n - 1) := fun j hj ↦ by
    rw [← dvd_sub_iff hj (i := n - 1) (by omega), ← dvd_add_right (dvd_refl (n : ℤ))]
    rw [Nat.cast_sub (by omega)]
    ring_nf
  have h3 : ∀ j < n, ((n : ℤ) ∣ 0 - j ↔ j = 0) := fun j hj ↦ by
    exact_mod_cast dvd_sub_iff hj (i := 0) (by omega)
  rw [coxeterRMatrix, finsum_shift_pow, map_cartanPart]
  congr 2
  · congr 1
    have hterm : ∀ j ∈ Finset.range n, Complex.exp (j * u / n) •
        coxeterComponent (traceForm ℂ) (rotation n) n j =
        (if j = 1 then Complex.exp (j * u / n) • (e ℂ ⊗ₜ[ℂ] f ℂ) else 0) +
        (if j = n - 1 then Complex.exp (j * u / n) • (f ℂ ⊗ₜ[ℂ] e ℂ) else 0) +
        if j = 0 then Complex.exp (j * u / n) • (2⁻¹ : ℂ) • hh else 0 := fun j hj ↦ by
      rw [Finset.mem_range] at hj
      simp only [coxeterComponent_rotation h0, h1 j hj, h2 j hj, h3 j hj, smul_add, smul_ite,
        smul_zero]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    rw [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, zero_div, Complex.exp_zero, one_smul]
    abel
  · have hterm : ∀ j ∈ Finset.Ico 1 n, Complex.exp (-(j * u / n)) •
        shift.lTensor g₂ (coxeterComponent (traceForm ℂ) (rotation n) n (-j)) -
        Complex.exp (j * u / n) •
          shift.rTensor g₂ (coxeterComponent (traceForm ℂ) (rotation n) n j) =
        if j = 1 then (Complex.exp (-(j * u / n)) - Complex.exp (j * u / n)) •
          (f ℂ ⊗ₜ[ℂ] f ℂ) else 0 := fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      have h4 : (n : ℤ) ∣ -1 - -j ↔ j = 1 := by
        rw [← h1 j hj.2, ← dvd_neg]
        ring_nf
      rw [(shift_coxeterComponent h0 _).1, (shift_coxeterComponent h0 _).2]
      simp only [h1 j hj.2, h4]
      split_ifs
      · rw [sub_smul]
      · rw [smul_zero, smul_zero, sub_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos (Finset.mem_Ico.2 (by omega)),
      Nat.cast_one, one_mul]

/-- The iterates of the map enter with the same factors: for `e ↦ f ↦ h` the sum of the map and its
square sends `e` to `f + h` and `f` to `h`. -/
theorem coxeterRMatrix_chain (u : ℂ) :
    coxeterRMatrix (traceForm ℂ) (rotation 2) 2 chain cartanPart u =
      (4⁻¹ : ℂ) • hh +
        (Complex.exp u - 1)⁻¹ • ((2⁻¹ : ℂ) • hh +
          Complex.exp (u / 2) • (e ℂ ⊗ₜ[ℂ] f ℂ + f ℂ ⊗ₜ[ℂ] e ℂ)) +
        (Complex.exp (-(u / 2)) • (e ℂ ⊗ₜ[ℂ] h ℂ + f ℂ ⊗ₜ[ℂ] (f ℂ + h ℂ)) -
          Complex.exp (u / 2) • ((f ℂ + h ℂ) ⊗ₜ[ℂ] f ℂ + h ℂ ⊗ₜ[ℂ] e ℂ)) := by
  obtain ⟨h1, h2, h3⟩ := chain_values
  have h4 : (chain ^ 2) (e ℂ) = h ℂ ∧ (chain ^ 2) (f ℂ) = 0 := by simp [pow_two, h1, h2, h3]
  have hd : ¬ (2 : ℤ) ∣ 1 := by decide
  rw [coxeterRMatrix, finsum_chain_pow, map_cartanPart]
  simp [Finset.sum_range_succ, coxeterComponent_rotation two_ne_zero, hd, h1, h2, h4, tmul_add,
    add_tmul, add_assoc]
  exact add_comm _ _

/-- For `n = 2` this is the r-matrix of the triple `α ↦ -α` of the extended diagram. -/
theorem coxeterRMatrix_sl2_eq :
    coxeterRMatrix (traceForm ℂ) (rotation 2) 2 shift cartanPart =
      trigonometricRMatrix triple rootVector isom cartanPart := by
  funext u
  rw [coxeterRMatrix_rotation le_rfl, trigonometricRMatrix_value]
  simp only [Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one, one_mul, smul_add, add_assoc]

/-- The conjugation of order `n` is a Coxeter automorphism for `n = 2` alone: for larger `n` its
fixed points commute too, and the eigenvectors of degree one are the multiples of `e`. -/
theorem isCoxeterAutomorphism_rotation_iff (n : ℕ) :
    IsCoxeterAutomorphism (rotation n) n (cartan ℂ) ↔ n = 2 := by
  constructor
  · intro hC
    have hζ := Complex.isPrimitiveRoot_exp n hC.ne_zero
    have hval := rotation_val n
    obtain ⟨he, hf, -⟩ := rotation_values n
    set ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    by_contra hn
    have h1 : ζ ≠ 1 := fun h ↦ by
      rw [h, one_smul] at he
      have := ((mem_cartan_iff ℂ _).1 ((hC.mem_iff _).2 he)).1
      simp [e, val_single] at this
    have h2 : ζ ^ 2 ≠ 1 := fun h ↦ by
      rcases (Nat.dvd_prime Nat.prime_two).1 (hζ.dvd_of_pow_eq_one 2 h) with rfl | rfl
      · exact h1 (by simpa using hζ.pow_eq_one)
      · exact hn rfl
    have htop : LieSubalgebra.lieSpan ℂ g₂ {x | rotation n x = ζ • x} ≤ strictUpper ℂ := by
      refine LieSubalgebra.lieSpan_le.2 fun x hx ↦ (mem_strictUpper_iff ℂ x).2 ?_
      have hx' := congrArg Subtype.val (show rotation n x = ζ • x from hx)
      rw [hval] at hx'
      have e1 := congrFun (congrFun hx' 0) 0
      have e2 := congrFun (congrFun hx' 1) 0
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        SetLike.val_smul, Matrix.smul_apply, smul_eq_mul] at e1 e2
      refine ⟨?_, ?_⟩
      · rw [inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _), ← mul_assoc, ← pow_two] at e2
        exact (mul_eq_zero.1 (show (ζ ^ 2 - 1) * x.1 1 0 = 0 by
          linear_combination -e2)).resolve_left (sub_ne_zero.2 h2)
      · exact (mul_eq_zero.1 (show (ζ - 1) * x.1 0 0 = 0 by linear_combination -e1)).resolve_left
          (sub_ne_zero.2 h1)
    rw [hC.lieSpan_eq_top] at htop
    exact h_notMem_strictUpper ℂ (htop (LieSubalgebra.mem_top _))
  · rintro rfl
    exact ⟨two_ne_zero, fun x ↦ (rotation_two_eq_self_iff x).symm, fun x hx y hy ↦
      congrArg Subtype.val (trivial_lie_zero (cartan ℂ) (cartan ℂ) ⟨x, hx⟩ ⟨y, hy⟩),
      lieSpan_rotation_two⟩

/-- The vectors of degree one: `e` has the weight `α`, and `f` has the weight `-α`. -/
theorem mem_coxeterWeightSpace_one (γ : Dual ℂ (cartan ℂ)) (x : g₂) :
    x ∈ coxeterWeightSpace (rotation 2) 2 (cartan ℂ) 1 γ ↔
      x.1 0 0 = 0 ∧ (x.1 0 1 ≠ 0 → γ = root₂) ∧ (x.1 1 0 ≠ 0 → γ = -root₂) := by
  have hneg : (-root₂) (hCartan ℂ) = -2 := by rw [LinearMap.neg_apply, root₂_hCartan]
  obtain ⟨h1, h2, h3⟩ := lie_h_val ℂ x
  rw [mem_coxeterWeightSpace, Int.cast_one, mul_one, exp_two, forall_lie_eq_iff, ext_iff_val,
    ext_iff_val, h1, h2, h3, rotation_val, exp_two]
  simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul, one_mul, inv_neg, inv_one, and_true]
  constructor
  · rintro ⟨h00, -, h01, h10⟩
    refine ⟨self_eq_neg.1 h00, fun hx ↦ form_ext ?_, fun hx ↦ form_ext ?_⟩
    · rw [root₂_hCartan, mul_right_cancel₀ hx h01]
    · rw [hneg]
      exact mul_right_cancel₀ hx (h10.symm.trans (neg_mul _ _).symm)
  · rintro ⟨h00, h01, h10⟩
    refine ⟨by rw [h00, neg_zero], by rw [h00, mul_zero], ?_, ?_⟩
    · by_cases hx : x.1 0 1 = 0
      · rw [hx, mul_zero, mul_zero]
      · rw [h01 hx, root₂_hCartan]
    · by_cases hx : x.1 1 0 = 0
      · rw [hx, mul_zero, mul_zero, neg_zero]
      · rw [h10 hx, hneg, neg_mul]

/-- The vector `e` has degree one and the weight `α`. -/
theorem e_mem : e ℂ ∈ coxeterWeightSpace (rotation 2) 2 (cartan ℂ) 1 root₂ :=
  (mem_coxeterWeightSpace_one _ _).2 ⟨(e_val ℂ).1, fun _ ↦ rfl, fun h ↦ absurd (e_val ℂ).2.2 h⟩

/-- The vector `f` has degree one and the weight `-α`. -/
theorem f_mem : f ℂ ∈ coxeterWeightSpace (rotation 2) 2 (cartan ℂ) 1 (-root₂) :=
  (mem_coxeterWeightSpace_one _ _).2 ⟨(f_val ℂ).1, fun h ↦ absurd (f_val ℂ).2.1 h, fun _ ↦ rfl⟩

/-- The conjugation of order two is a Coxeter automorphism. -/
theorem isCoxeterAutomorphism_rotation : IsCoxeterAutomorphism (rotation 2) 2 (cartan ℂ) :=
  (isCoxeterAutomorphism_rotation_iff 2).2 rfl

/-- The simple weights are the two roots. -/
theorem simpleWeights_rotation :
    simpleWeights isCoxeterAutomorphism_rotation = {root₂, -root₂} := by
  ext γ
  constructor
  · intro hγ
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hγ
    obtain ⟨h00, h01, h10⟩ := (mem_coxeterWeightSpace_one γ x).1 hx
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact hx0 ((ext_iff_val ℂ x 0).2
      ⟨h00, not_not.1 (mt h01 hne.1), not_not.1 (mt h10 hne.2)⟩)
  · rintro (rfl | rfl) hbot
    · have h1 := (e_val ℂ).2.1
      simp [(Submodule.mem_bot ℂ).1 (hbot ▸ e_mem)] at h1
    · have h1 := (f_val ℂ).2.2
      simp [(Submodule.mem_bot ℂ).1 (hbot ▸ f_mem)] at h1

/-- The triple that sends `α` to `-α`. -/
def rootTriple : BelavinDrinfeldTriple ((cartan ℂ).dualForm (traceForm ℂ))
    ((↑) : simpleWeights isCoxeterAutomorphism_rotation → Dual ℂ (cartan ℂ)) :=
  singleTriple ⟨root₂, by simp [simpleWeights_rotation]⟩ ⟨-root₂, by simp [simpleWeights_rotation]⟩
    (fun h ↦ neg_root_ne (congrArg Subtype.val h)) (by simp)

/-- The vector `e` spans the subalgebra of the triple. -/
theorem mem_simpleSubalgebra (x : g₂) :
    x ∈ simpleSubalgebra rootTriple.source ↔ x ∈ strictUpper ℂ := by
  constructor
  · refine fun hx ↦ LieSubalgebra.lieSpan_le.2 (fun y hy ↦ ?_) hx
    obtain ⟨γ, hγ, hy⟩ := Set.mem_iUnion₂.1 hy
    obtain rfl := Finset.mem_singleton.1 hγ
    obtain ⟨h00, -, h10⟩ := (mem_coxeterWeightSpace_one _ y).1 hy
    exact (mem_strictUpper_iff ℂ y).2 ⟨not_not.1 (mt h10 neg_root_ne.symm), h00⟩
  · exact fun hx ↦ strictUpper_le ℂ (LieSubalgebra.subset_lieSpan (Set.mem_iUnion₂.2
      ⟨_, Finset.mem_singleton_self _, e_mem⟩)) hx

/-- The isomorphism of the triple, extended by zero, is the map `e ↦ f`, up to a nonzero factor. -/
theorem isTripleExtension_iff (θ : End ℂ g₂) :
    IsTripleExtension rootTriple θ ↔ ∃ c : ℂ, c ≠ 0 ∧ θ = c • shift := by
  have hf : (f ℂ).1 1 0 = 1 := (f_val ℂ).2.2
  have hmul : ∀ y ∈ coxeterWeightSpace (rotation 2) 2 (cartan ℂ) 1 root₂, y = y.1 0 1 • e ℂ :=
    fun y hy ↦ by
    obtain ⟨h00, -, h10⟩ := (mem_coxeterWeightSpace_one _ y).1 hy
    conv_lhs => rw [decomp ℂ y]
    rw [h00, not_not.1 (mt h10 neg_root_ne.symm), zero_smul, zero_smul, zero_add, add_zero]
  constructor
  · intro hθ
    have hmap : (coxeterWeightSpace (rotation 2) 2 (cartan ℂ) 1 root₂).map θ =
        coxeterWeightSpace (rotation 2) 2 (cartan ℂ) 1 (-root₂) :=
      hθ.map_simple ⟨_, Finset.mem_singleton_self _⟩
    obtain ⟨h00, h01, -⟩ := (mem_coxeterWeightSpace_one _ _).1
      (hmap ▸ Submodule.mem_map_of_mem e_mem)
    obtain ⟨c, hθe⟩ : ∃ c : ℂ, θ (e ℂ) = c • f ℂ := by
      refine ⟨(θ (e ℂ)).1 1 0, ?_⟩
      conv_lhs => rw [decomp ℂ (θ (e ℂ))]
      rw [h00, not_not.1 (mt h01 neg_root_ne), zero_smul, zero_smul, add_zero, add_zero]
    have hθf : θ (f ℂ) = 0 := apply_eq_zero hθ f_mem fun h ↦
      one_ne_zero (hf.symm.trans ((mem_simpleSubalgebra _).1 h).1)
    have hθh : θ (h ℂ) = 0 := apply_eq_zero (j := 0) (γ := 0) hθ (mem_coxeterWeightSpace.2 ⟨by
      simp [(rotation_values 2).2.2], (forall_lie_eq_iff _ _).2 (by simp)⟩) fun h ↦
      h_notMem_strictUpper ℂ ((mem_simpleSubalgebra _).1 h)
    refine ⟨c, fun h0 ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
    · obtain ⟨y, hy, hyf⟩ := Submodule.mem_map.1 (hmap ▸ f_mem)
      rw [hmul y hy, map_smul, hθe, h0, zero_smul, smul_zero] at hyf
      simp [← hyf] at hf
    · conv_lhs => rw [decomp ℂ x]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hθf, hθh, hθe, smul_zero, smul_zero,
        zero_add, add_zero, smul_comm]
      rfl
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun γ ↦ ?_, fun x hx y hy ↦ ?_, fun j γ hd x hx ↦ ?_⟩
    · obtain ⟨γ, hγ⟩ := γ
      obtain rfl := Finset.mem_singleton.1 hγ
      change (coxeterWeightSpace (rotation 2) 2 (cartan ℂ) 1 root₂).map (c • shift) =
        coxeterWeightSpace (rotation 2) 2 (cartan ℂ) 1 (-root₂)
      refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun y _ ↦ Submodule.smul_mem _ _ <|
        Submodule.smul_mem _ _ f_mem) fun y hy ↦ ?_
      obtain ⟨h00, h01, -⟩ := (mem_coxeterWeightSpace_one _ y).1 hy
      refine ⟨(c⁻¹ * y.1 1 0) • e ℂ, Submodule.smul_mem _ _ e_mem, ?_⟩
      conv_rhs => rw [decomp ℂ y, h00, not_not.1 (mt h01 neg_root_ne)]
      rw [map_smul, LinearMap.smul_apply, shift_values.1, smul_smul, mul_right_comm,
        inv_mul_cancel₀ hc, one_mul, zero_smul, zero_smul, add_zero, add_zero]
    · have hS : ∀ z ∈ simpleSubalgebra rootTriple.source, z = z.1 0 1 • e ℂ := fun z hz ↦ by
        obtain ⟨h10, h00⟩ := (mem_simpleSubalgebra z).1 hz
        conv_lhs => rw [decomp ℂ z, h00, h10, zero_smul, zero_smul, zero_add, add_zero]
      rw [hS x hx, hS y hy]
      simp [shift_values.1]
    · refine smul_eq_zero_of_right c (smul_eq_zero_of_left (not_not.1 fun h01 ↦ h01 ?_) _)
      suffices hxS : x ∈ simpleSubalgebra rootTriple.source by
        rw [Submodule.disjoint_def.1 (disjoint_iff.2 hd) x hx hxS]
        rfl
      have hw := (forall_lie_eq_iff γ x).1 (mem_coxeterWeightSpace.1 hx).2
      obtain ⟨h1, h2, h3⟩ := lie_h_val ℂ x
      rw [hw] at h1 h2 h3
      have hγ : γ (hCartan ℂ) = 2 := mul_right_cancel₀ h01 h2
      rw [hγ] at h1 h3
      refine (mem_simpleSubalgebra x).2 ((mem_strictUpper_iff ℂ x).2 ⟨?_, ?_⟩)
      · have h3' : 2 * x.1 1 0 = -(2 * x.1 1 0) := h3
        linear_combination h3' / 4
      · have h1' : 2 * x.1 0 0 = 0 := h1
        linear_combination h1' / 2

end Sl2

end FurtherNotions.TwistedSanity

/-! ### An outer automorphism of `sl₃` -/

namespace FurtherNotions.OuterExample

open LieAlgebra.SpecialLinear (sl)
open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The automorphism `x ↦ -P xᵀ P⁻¹` is a Coxeter automorphism with Coxeter number six. -/
theorem isCoxeterAutomorphism_twist : IsCoxeterAutomorphism twist 6 line where
  ne_zero := by norm_num
  mem_iff _ := twist_eq_self_iff.symm
  lie_eq_zero _ hx _ hy := lie_line hx hy
  lieSpan_eq_top := lieSpan_eq_top

/-- The Coxeter number and the fixed subalgebra are determined. -/
theorem isCoxeterAutomorphism_twist_iff {h : ℕ} {H : LieSubalgebra ℂ (sl (Fin 3) ℂ)} :
    IsCoxeterAutomorphism twist h H ↔ h = 6 ∧ H = line := by
  refine ⟨fun hH => ⟨?_, ?_⟩, fun ⟨h6, hH⟩ => h6 ▸ hH ▸ isCoxeterAutomorphism_twist⟩
  · have hp := Complex.isPrimitiveRoot_exp h hH.ne_zero
    have hω := Complex.isPrimitiveRoot_exp 6 (by norm_num)
    have h20 : E 2 0 ≠ 0 := E_ne_zero _
    refine Nat.dvd_antisymm ?_ ?_
    · obtain ⟨y, hy, hy0⟩ : ∃ y, twist y = Complex.exp (2 * Real.pi * Complex.I / h) • y ∧
          y ≠ 0 := by
        by_contra! h0
        have hle : (⊤ : LieSubalgebra ℂ (sl (Fin 3) ℂ)) ≤ ⊥ :=
          hH.lieSpan_eq_top ▸ LieSubalgebra.lieSpan_le.2 fun y hy => h0 y hy
        exact h20 (hle (LieSubalgebra.mem_top (E 2 0)))
      have h6 := iterate_apply_of_lieSpan_eq_top twist ω_pow_six lieSpan_eq_top y
      rw [iterate_apply_of_eq_smul hy] at h6
      exact hp.dvd_of_pow_eq_one 6 (smul_left_injective ℂ hy0 (h6.trans (one_smul ℂ y).symm))
    · have h := iterate_apply_of_lieSpan_eq_top twist hp.pow_eq_one hH.lieSpan_eq_top (E 2 0)
      rw [iterate_apply_of_eq_smul twist_E_two_zero] at h
      exact hω.dvd_of_pow_eq_one _ (smul_left_injective ℂ h20 (h.trans (one_smul ℂ _).symm))
  · exact LieSubalgebra.ext _ _ fun x => (hH.mem_iff x).trans twist_eq_self_iff

/-- The two simple weights take the values `1` and `-2` at `D`. -/
theorem mem_simpleWeights_iff {γ : Dual ℂ line} :
    γ ∈ simpleWeights isCoxeterAutomorphism_twist ↔ γ lineD = 1 ∨ γ lineD = -2 := by
  have hmem : ∀ x, x ∈ coxeterWeightSpace twist 6 line 1 γ ↔
      twist x = ω • x ∧ ⁅D, x⁆ = γ lineD • x := fun x => by
    refine Submodule.mem_inf.trans (and_congr ?_ mem_iInf_eigenspace_iff)
    rw [Module.End.mem_eigenspace_iff, Int.cast_one, mul_one]
    rfl
  rw [simpleWeights, Set.mem_ofPred_eq, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x, hx, hx0⟩
    obtain ⟨h1, h2⟩ := (hmem x).1 hx
    have hs := eq_of_twist_eq_smul h1
    have hb : ∀ i j, ((![1, 0, -1] : Fin 3 → ℂ) i - (![1, 0, -1] : Fin 3 → ℂ) j) * x.1 i j =
        γ lineD * x.1 i j := fun i j => by
      have h : (D.1 * x.1 - x.1 * D.1) i j = γ lineD * x.1 i j :=
        congrArg (fun y : sl (Fin 3) ℂ => y.1 i j) h2
      rw [← h, val_D, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
    by_cases h01 : x.1 0 1 = 0
    · have h20 : x.1 2 0 ≠ 0 := fun h20 =>
        hx0 (by rw [hs, h01, h20, zero_smul, zero_smul, add_zero])
      exact .inr (mul_right_cancel₀ h20 ((hb 2 0).symm.trans (by simp; norm_num)))
    · exact .inl (mul_right_cancel₀ h01 ((hb 0 1).symm.trans (by simp)))
  · rintro (h | h)
    · exact ⟨_, (hmem _).2 ⟨twist_E_add, by rw [h, one_smul, lie_D_add]⟩, E_add_ne_zero⟩
    · exact ⟨_, (hmem _).2 ⟨twist_E_two_zero, by rw [h, lie_D_two_zero]⟩, E_ne_zero _⟩

/-- The two simple weights have different square lengths, so that only the empty triple exists. -/
theorem source_eq_empty {B : LinearMap.BilinForm ℂ (sl (Fin 3) ℂ)} (hB : B D D ≠ 0)
    (T : BelavinDrinfeldTriple (line.dualForm B)
      ((↑) : simpleWeights isCoxeterAutomorphism_twist → Dual ℂ line)) : T.source = ∅ := by
  have hmap : ∀ γ : T.source,
      T.map γ = (γ : simpleWeights isCoxeterAutomorphism_twist) := fun γ => by
    have aux : ∀ a b : ℂ, b * b = a * a → a = 1 ∨ a = -2 → b = 1 ∨ b = -2 → b = a := by
      rintro a b h (rfl | rfl) (rfl | rfl)
      exacts [rfl, by norm_num at h, by norm_num at h, rfl]
    have h := T.form_map γ γ
    rw [dualForm_line hB, dualForm_line hB, div_left_inj' hB] at h
    exact Subtype.ext (line_ext (aux _ _ h (mem_simpleWeights_iff.1 γ.1.2)
      (mem_simpleWeights_iff.1 (T.map γ).1.2)))
  by_contra! h
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨k, c, -, -, hc⟩ := T.nilpotent ⟨γ, hγ⟩
  exact hc (by rw [hmap]; exact (c _).2)

/-- The identity is no Coxeter automorphism: its fixed points do not commute. -/
theorem not_isCoxeterAutomorphism_refl (h : ℕ) (H : LieSubalgebra ℂ (sl (Fin 3) ℂ)) :
    ¬ IsCoxeterAutomorphism LieEquiv.refl h H := fun hH => by
  have h0 := hH.lie_eq_zero (E 0 1) ((hH.mem_iff _).2 rfl) (E 1 2) ((hH.mem_iff _).2 rfl)
  rw [lie_E _ _ (by decide)] at h0
  exact E_ne_zero _ h0

/-- The negative transpose, an outer involution, is no Coxeter automorphism: the skew-symmetric
matrices do not commute. -/
theorem not_isCoxeterAutomorphism_transpose (C : sl (Fin 3) ℂ ≃ₗ⁅ℂ⁆ sl (Fin 3) ℂ)
    (hC : ∀ x, (C x).1 = -x.1ᵀ) (h : ℕ) (H : LieSubalgebra ℂ (sl (Fin 3) ℂ)) :
    ¬ IsCoxeterAutomorphism C h H := fun hH => by
  have hfix : ∀ i j (hij : i ≠ j), C (E i j hij - E j i hij.symm) = E i j hij - E j i hij.symm :=
    fun i j hij => Subtype.ext <| by
      rw [hC]
      change -((E i j hij).1 - (E j i hij.symm).1)ᵀ = (E i j hij).1 - (E j i hij.symm).1
      rw [val_E, val_E, transpose_sub, transpose_single, transpose_single, neg_sub]
  have h0 := hH.lie_eq_zero _ ((hH.mem_iff _).2 (hfix 0 1 (by decide))) _
    ((hH.mem_iff _).2 (hfix 1 2 (by decide)))
  have h1 : (((E 0 1).1 - (E 1 0).1) * ((E 1 2).1 - (E 2 1).1) -
      ((E 1 2).1 - (E 2 1).1) * ((E 0 1).1 - (E 1 0).1)) 0 2 = 0 :=
    congrArg (fun y : sl (Fin 3) ℂ => y.1 0 2) h0
  simp [val_E, sub_mul, mul_sub] at h1

/-- The automorphism is outer: it lies on no entire family of automorphisms through the identity. -/
theorem not_exists_path_twist : ¬ ∃ φ : ℂ → sl (Fin 3) ℂ ≃ₗ⁅ℂ⁆ sl (Fin 3) ℂ, (∀ x, φ 0 x = x) ∧
    (∀ (x : sl (Fin 3) ℂ) (ξ : Dual ℂ (sl (Fin 3) ℂ)), Differentiable ℂ fun u => ξ (φ u x)) ∧
      φ 1 = twist := by
  rintro ⟨φ, h0, hφ, h1⟩
  have hs : IsSimple ℂ (sl (Fin 3) ℂ) := SlTrace.isSimple_sl 1
  have h6 : (twist : sl (Fin 3) ℂ →ₗ[ℂ] sl (Fin 3) ℂ) ^ 6 = 1 := LinearMap.ext fun x => by
    rw [Module.End.pow_apply]
    exact iterate_apply_of_lieSpan_eq_top twist ω_pow_six lieSpan_eq_top x
  obtain ⟨H, bas, -⟩ := TypeATwo.exists_sl_three_basis
  have := bas.isCartanSubalgebra
  obtain ⟨ψ, hψ⟩ := FurtherTheorems.TwistedTrigonometric.exists_forall_mem_map_eq twist (by norm_num)
    h6 (fun x y hx hy => lie_line (twist_eq_self_iff.1 hx) (twist_eq_self_iff.1 hy)) φ h0 hφ h1 H
  let f : H →ₗ[ℂ] Submodule.span ℂ {D} :=
    ((ψ : sl (Fin 3) ℂ →ₗ[ℂ] sl (Fin 3) ℂ) ∘ₗ H.incl.toLinearMap).codRestrict _
      fun x => twist_eq_self_iff.1 (hψ x x.2)
  have hle := LinearMap.finrank_le_finrank_of_injective (f := f) fun x y hxy =>
    Subtype.ext (ψ.injective (congrArg Subtype.val hxy))
  have hge := bas.linearIndependent_baseSupp.fintype_card_le_finrank
  rw [Subspace.dual_finrank_eq, Fintype.card_fin] at hge
  have := finrank_span_singleton (K := ℂ) D_ne_zero
  omega

end FurtherNotions.OuterExample

namespace ComparisonTheorems.TrigonometricSanity

open FurtherNotions FurtherNotions.OuterExample
open LieAlgebra.SpecialLinear (sl)

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] isSimple_sl_three

/-- The source's family of the flip of the diagram of `sl₃` is not the family of the identity: the
r-matrix of this automorphism and the triple without labels is a nondegenerate trigonometric
solution, and it is not equivalent to the r-matrix of any triple of the extended diagram. -/
theorem coxeterRMatrix_twist_of_no_triple {B : LinearMap.BilinForm ℂ (sl (Fin 3) ℂ)}
    (hB : B.Nondegenerate) (hs : B.IsSymm) (hi : B.lieInvariant (sl (Fin 3) ℂ))
    {r : ℂ → sl (Fin 3) ℂ ⊗[ℂ] sl (Fin 3) ℂ}
    (hr : r = coxeterRMatrix B twist 6 0 ((2⁻¹ : ℂ) • cartanCasimir B line)) :
    IsDifferenceYangBaxterSolution r Set.univ ∧ IsNondegenerateOn r Set.univ ∧ IsTrigonometric r ∧
      ∀ (H : LieSubalgebra ℂ (sl (Fin 3) ℂ)) [H.IsCartanSubalgebra] (b : (rootSystem H).Base)
        (θ : H.root) (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
        (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (E F : Option b.support → sl (Fin 3) ℂ) (e : Dual ℂ H → sl (Fin 3) ℂ)
        (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
          rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
        IsNormalisedRootVectors B H e → IsTripleIsomorphism T E F ϑ → IsCompatibleCartanPart T r₀ →
        ¬IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀) := by
  let T₀ : BelavinDrinfeldTriple (line.dualForm B)
      ((↑) : simpleWeights isCoxeterAutomorphism_twist → Dual ℂ line) :=
    ⟨∅, ∅, Equiv.refl _, fun γ => absurd γ.2 (Finset.notMem_empty _),
      fun γ => absurd γ.2 (Finset.notMem_empty _)⟩
  have hθ₀ : IsTripleExtension T₀ 0 := TwistedSanity.isTripleExtension_zero_iff.2 rfl
  have hcomm : ∀ t : line ⊗[ℂ] line, TensorProduct.comm ℂ line line t = t := fun t => by
    induction t with
    | zero => exact map_zero _
    | add x y hx hy => rw [map_add, hx, hy]
    | tmul x y =>
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 x.2
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 y.2
      rw [show x = a • lineD from Subtype.ext ha.symm, show y = b • lineD from Subtype.ext hb.symm,
        TensorProduct.comm_tmul, smul_tmul_smul, smul_tmul_smul, mul_comm]
  have hr₀ : IsCompatibleCartanPart T₀ ((2⁻¹ : ℂ) • cartanCasimir B line) := by
    refine ⟨?_, fun γ => absurd γ.2 (Finset.notMem_empty _)⟩
    rw [hcomm, ← add_smul]
    norm_num
  obtain ⟨h1, h2, h3⟩ := TwistedSanity.coxeterRMatrix_isSolution hB hs hi hθ₀ hr₀
  rw [← hr] at h1 h2 h3
  refine ⟨h1, h2, h3, fun H _ b θ hθ T E F e ϑ r₀ he hϑ hr₀' heq => not_exists_path_twist ?_⟩
  refine FurtherTheorems.TwistedTrigonometric.exists_path_of_isHolomorphicallyEquivalent hB hs hi
    hϑ.2.2.1 he hϑ hr₀' h1.1 heq (p := 2 * Real.pi * Complex.I) (.of_forall fun u => ?_)
  rw [hr]
  exact TwistedSanity.coxeterRMatrix_add_two_pi_mul_I hB hs hi hθ₀ hr₀ u

end ComparisonTheorems.TrigonometricSanity

end
