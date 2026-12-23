/-
The points of the coordinate ring of an SL_n-character variety are the characters.
-/
import Canon.Lemmas.Checks.Skein.TraceFunctions
import Canon.Lemmas.InvariantTheory.TraceKernel
import Mathlib.RingTheory.Jacobson.Ring

/-!
# The points of an `SL_n`-character variety

For a finitely generated group `G` and an algebraically closed field `K` of characteristic zero,
Sikora (Proposition 2.1) puts the homomorphisms from the universal character ring of `G` to `K` in
correspondence with the characters of the representations of `G` in `SL_n(K)`.  This file proves it
for `Skein.SLnWeb.characterRing`, which is the universal character ring modulo its nilradical.

## Main results

* `Checks.CharacterPoints.exists_eq_eval`: every homomorphism from the ring to `K` is the evaluation
  at a representation.
* `Checks.CharacterPoints.bijOn_character`: taking the values at the trace functions is a bijection
  from these homomorphisms to the set of characters.
-/

open Matrix Skein.SLnWeb InvariantTheory
open scoped MatrixGroups

noncomputable section

namespace Checks.CharacterPoints

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ} {G : Type*} [Group G]
  [Group.FG G]

omit [CharZero K] in
/-- An invertible matrix conjugates like a matrix of determinant one. -/
theorem exists_conj_eq [NeZero n] (g : GL (Fin n) K) : ∃ A : SL(n, K),
    ∀ M : Matrix (Fin n) (Fin n) K, A.1 * M * (A⁻¹ : SL(n, K)).1 = g.1 * M * (g⁻¹).1 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (g.1.det)⁻¹ (NeZero.pos n)
  have hg : g.1.det ≠ 0 := (g.isUnit.map Matrix.detMonoidHom).ne_zero
  have hr0 : r ≠ 0 := fun h => inv_ne_zero hg (by rw [← hr, h, zero_pow (NeZero.ne n)])
  let A : SL(n, K) := ⟨r • g.1, by rw [det_smul, Fintype.card_fin, hr, inv_mul_cancel₀ hg]⟩
  have hA : (A⁻¹ : SL(n, K)).1 = r⁻¹ • (g⁻¹).1 := by
    have h1 : A.1 * (r⁻¹ • (g⁻¹).1) = 1 := by
      change (r • g.1) * _ = 1
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hr0, one_smul, Units.mul_inv]
    rw [← mul_one (A⁻¹ : SL(n, K)).1, ← h1, ← mul_assoc, ← SpecialLinearGroup.coe_mul,
      inv_mul_cancel, SpecialLinearGroup.coe_one, one_mul]
  refine ⟨A, fun M => ?_⟩
  rw [hA]
  change (r • g.1) * M * _ = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hr0, one_smul]

/-- The map on functions of representations that composes with conjugation by an invertible
matrix. -/
def conjHom [NeZero n] (g : GL (Fin n) K) : ((G →* SL(n, K)) → K) →ₐ[K] ((G →* SL(n, K)) → K) where
  toFun f ρ := f (conjugate (exists_conj_eq g).choose ρ)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

omit [CharZero K] [Group.FG G] in
/-- The matrices of entry functions are conjugated. -/
theorem map_conjHom_entryMatrix [NeZero n] (g : GL (Fin n) K) (h : G) :
    (entryMatrix K n h).map (conjHom g) =
      g.1.map (algebraMap K _) * entryMatrix K n h * (g⁻¹).1.map (algebraMap K _) := by
  funext i j ρ
  have h1 := congrFun (congrFun ((exists_conj_eq g).choose_spec (ρ h).1) i) j
  refine h1.trans ?_
  simp [entryMatrix, mul_apply, Finset.sum_apply]

/-- A regular function is a combination of products of a fixed number of entries. -/
theorem exists_mem_entryProductSpan [NeZero n] {f : (G →* SL(n, K)) → K}
    (hf : f ∈ regularFunctions K n G) : ∃ d, f ∈ entryProductSpan K n G d := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨g, i, j⟩, rfl⟩ := hx
    exact ⟨1, Submodule.subset_span ⟨(fun _ => g, fun _ => i, fun _ => j), by simp; rfl⟩⟩
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(Fin.elim0, Fin.elim0, Fin.elim0), by simp⟩)
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, add_mem (entryProductSpan_mono (le_max_left _ _) ha)
      (entryProductSpan_mono (le_max_right _ _) hb)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, mul_mem_entryProductSpan ha hb⟩

/-- A trace monomial of matrices of entry functions, one of the matrices being `1`, is an invariant
regular function. -/
theorem permTrace_mem_characterRing {d : ℕ} (s : Fin d → G) (σ : Equiv.Perm (Option (Fin d))) :
    permTrace Matrix.trace trace_mul_comm σ
      (fun o => o.elim 1 fun z => entryMatrix K n (s z)) ∈ characterRing K n G := by
  let W : G →* Matrix (Fin n) (Fin n) ((G →* SL(n, K)) → K) :=
    { toFun := entryMatrix K n, map_one' := entryMatrix_one, map_mul' := entryMatrix_mul }
  have h : (fun o : Option (Fin d) => o.elim 1 fun z => entryMatrix K n (s z)) =
      W ∘ fun o => o.elim 1 s := by
    funext o
    cases o with
    | none => exact (map_one W).symm
    | some z => rfl
  rw [h, ← permTrace_comp_hom]
  refine Subalgebra.prod_mem _ fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h c =>
    convert (traceFun K n (orbitProd σ (fun o => o.elim 1 s) (Function.minimalPeriod σ c) c)).2
    funext ρ
    simp [cycleTrace, W, entryMatrix, traceFun, Matrix.trace, Finset.sum_apply]

/-- Functions in the kernel of a homomorphism from the invariant ring have no combination equal to
`1` with regular functions as coefficients. -/
theorem sum_ne_one [NeZero n] (φ : characterRing K n G →ₐ[K] K)
    (c : RingHom.ker φ →₀ regularFunctions K n G) :
    (c.sum fun f r => r.1 * f.1.1) ≠ 1 := by
  classical
  intro hc
  obtain ⟨d, hd⟩ : ∃ d, ∀ f ∈ c.support, (c f).1 ∈ entryProductSpan K n G d := by
    choose e he using fun f => exists_mem_entryProductSpan (c f).2
    exact ⟨c.support.sup e, fun f hf => entryProductSpan_mono (Finset.le_sup hf) (he f)⟩
  let Y : RingHom.ker φ × (Fin d → G) → Option (Fin d) →
      Matrix (Fin n) (Fin n) ((G →* SL(n, K)) → K) := fun p o =>
    o.elim (p.1.1.1 • 1) fun z => entryMatrix K n (p.2 z)
  have hmem : (1 : (G →* SL(n, K)) → K) ∈ Submodule.span K
      (Set.range fun p : (RingHom.ker φ × (Fin d → G)) × (Option (Fin d) → Fin n) ×
        (Option (Fin d) → Fin n) => ∏ x, Y p.1 x (p.2.1 x) (p.2.2 x)) := by
    rw [← hc]
    refine Submodule.sum_mem _ fun f hf => ?_
    refine (Submodule.span_le (p := Submodule.comap (LinearMap.mulRight K f.1.1)
      (Submodule.span K _))).2 ?_ (hd f hf)
    rintro _ ⟨⟨s, i, j⟩, rfl⟩
    refine Submodule.subset_span ⟨⟨(f, s), fun o => o.elim 0 i, fun o => o.elim 0 j⟩, ?_⟩
    simp [Y, Fintype.prod_option, mul_comm]
  have key := mem_span_permTrace_of_invariant Y conjHom (fun g p o => by
    cases o with
    | none =>
      have h1 : conjHom g p.1.1.1 = p.1.1.1 :=
        funext fun ρ => p.1.1.2.2 _ ρ
      have h2 : g.1.map (algebraMap K ((G →* SL(n, K)) → K)) *
          (g⁻¹).1.map (algebraMap K _) = 1 := by
        rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
      simp only [Y, Option.elim_none]
      rw [Matrix.map_smul' _ _ _ (map_mul (conjHom g)), Matrix.map_one _ (map_zero _) (map_one _),
        h1, Matrix.mul_smul, Matrix.smul_mul, mul_one, h2]
    | some z => exact map_conjHom_entryMatrix g (p.2 z)) hmem fun g => map_one (conjHom g)
  have hle : Submodule.span K (Set.range fun p : (RingHom.ker φ × (Fin d → G)) ×
      Equiv.Perm (Option (Fin d)) => permTrace Matrix.trace trace_mul_comm p.2 (Y p.1)) ≤
      ((RingHom.ker φ).restrictScalars K).map (characterRing K n G).val.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨⟨f, s⟩, σ⟩, rfl⟩
    refine ⟨f.1 * ⟨_, permTrace_mem_characterRing s σ⟩, Ideal.mul_mem_right _ _ f.2, ?_⟩
    exact (permTrace_slot_smul σ f.1.1 1 _).symm
  obtain ⟨f, hf, h1⟩ := hle key
  have hf1 : f = 1 := Subtype.ext h1
  have hf0 : φ f = 0 := hf
  rw [hf1, map_one] at hf0
  exact one_ne_zero hf0

/-- The ring of regular functions is finitely generated. -/
theorem finiteType_regularFunctions : Algebra.FiniteType K (regularFunctions K n G) := by
  obtain ⟨S, hS, hfin⟩ := Monoid.fg_iff.1 (Group.fg_iff_monoid_fg.1 ‹Group.FG G›)
  have := hfin.to_subtype
  let B := Algebra.adjoin K (Set.range fun x : S × Fin n × Fin n =>
    entryMatrix K n (x.1 : G) x.2.1 x.2.2)
  have h : ∀ g ∈ Submonoid.closure S, ∀ i j, entryMatrix K n g i j ∈ B := fun g hg => by
    induction hg using Submonoid.closure_induction with
    | mem g hg => exact fun i j => Algebra.subset_adjoin ⟨(⟨g, hg⟩, i, j), rfl⟩
    | one =>
      intro i j
      rw [entryMatrix_one, one_apply]
      split_ifs
      exacts [one_mem _, zero_mem _]
    | mul g h _ _ hg hh =>
      intro i j
      rw [entryMatrix_mul, mul_apply]
      exact sum_mem fun k _ => mul_mem (hg i k) (hh k j)
  have hB : regularFunctions K n G = B := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
    · rintro _ ⟨⟨g, i, j⟩, rfl⟩
      exact h g (hS ▸ Submonoid.mem_top g) i j
    · rintro _ ⟨⟨g, i, j⟩, rfl⟩
      exact ⟨((g : G), i, j), rfl⟩
  rw [← Subalgebra.fg_iff_finiteType, hB]
  exact Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩

/-- A homomorphism from the ring of regular functions to the ground field is the evaluation at a
representation. -/
theorem exists_eq_eval_regularFunctions (ψ : regularFunctions K n G →ₐ[K] K) :
    ∃ ρ : G →* SL(n, K), ∀ f, ψ f = f.1 ρ := by
  let M : G → Matrix (Fin n) (Fin n) (regularFunctions K n G) := fun g =>
    Matrix.of fun i j => ⟨entryMatrix K n g i j, Algebra.subset_adjoin ⟨(g, i, j), rfl⟩⟩
  have hM : ∀ g, (M g).map (regularFunctions K n G).val = entryMatrix K n g := fun _ => rfl
  have hinj : Function.Injective fun A : Matrix (Fin n) (Fin n) (regularFunctions K n G) =>
      A.map (regularFunctions K n G).val :=
    Matrix.map_injective Subtype.val_injective
  let ρ : G →* SL(n, K) := MonoidHom.mk' (fun g => ⟨(M g).map ψ, by
      rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det, show (M g).det = 1 from Subtype.ext (by
        change (regularFunctions K n G).val (M g).det = 1
        rw [AlgHom.map_det, AlgHom.mapMatrix_apply, hM]
        funext ρ
        change Pi.evalRingHom _ ρ (Matrix.det _) = 1
        rw [RingHom.map_det]
        exact (ρ g).2), map_one]⟩) fun g h => Subtype.ext (by
      change (M (g * h)).map ψ = (M g).map ψ * (M h).map ψ
      rw [← Matrix.map_mul]
      refine congrArg (fun A : Matrix _ _ _ => A.map ψ) (hinj ?_)
      change (M (g * h)).map _ = (M g * M h).map _
      rw [Matrix.map_mul, hM, hM, hM, entryMatrix_mul])
  refine ⟨ρ, fun f => ?_⟩
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨g, i, j⟩, rfl⟩ := hx
    rfl
  | algebraMap r => exact ψ.commutes r
  | add x y hx hy h1 h2 => exact (map_add ψ ⟨x, hx⟩ ⟨y, hy⟩).trans (congrArg₂ _ h1 h2)
  | mul x y hx hy h1 h2 => exact (map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩).trans (congrArg₂ _ h1 h2)

/-- **Every homomorphism from the coordinate ring of the character variety to the ground field is
the evaluation at a representation.** -/
theorem exists_eq_eval (φ : characterRing K n G →ₐ[K] K) :
    ∃ ρ : G →* SL(n, K), ∀ f, φ f = f.1 ρ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, fun f => ?_⟩
    have h : f = algebraMap K (characterRing K 0 G) (f.1 1) := Subtype.ext (funext fun ρ =>
      congrArg f.1 (MonoidHom.ext fun g => Subtype.ext (Subsingleton.elim _ _)))
    rw [h, φ.commutes]
    rfl
  have : NeZero n := ⟨hn.ne'⟩
  let v : RingHom.ker φ → regularFunctions K n G := fun f => ⟨f.1.1, f.1.2.1⟩
  have hJ : Ideal.span (Set.range v) ≠ ⊤ := fun h => by
    obtain ⟨c, hc⟩ := (Finsupp.mem_ideal_span_range_iff_exists_finsupp (v := v)).1
      ((Ideal.eq_top_iff_one _).1 h)
    refine sum_ne_one φ c ?_
    have := congrArg (regularFunctions K n G).val hc
    rwa [map_finsuppSum, map_one] at this
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hJ
  have := finiteType_regularFunctions (K := K) (n := n) (G := G)
  let _ : Field (regularFunctions K n G ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType K (regularFunctions K n G ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K m) (Ideal.Quotient.mkₐ_surjective K m)
  have : Module.Finite K (regularFunctions K n G ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing K _
  let e : K ≃ₐ[K] (regularFunctions K n G ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId K _)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨ρ, hρ⟩ := exists_eq_eval_regularFunctions
    ((e.symm : _ →ₐ[K] K).comp (Ideal.Quotient.mkₐ K m))
  refine ⟨ρ, fun f => ?_⟩
  have hf : f - algebraMap K _ (φ f) ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, φ.commutes, Algebra.algebraMap_self_apply, sub_self]
  have h0 : v ⟨_, hf⟩ ∈ m := hle (Ideal.subset_span ⟨_, rfl⟩)
  have h1 := hρ (v ⟨_, hf⟩)
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2 h0,
    map_zero] at h1
  exact (sub_eq_zero.1 h1.symm).symm

/-- **The homomorphisms from the coordinate ring of the character variety to the ground field are
the characters** (Sikora, Proposition 2.1): taking the values at the trace functions is a
bijection onto the set of characters of representations in `SL_n(K)`. -/
theorem bijOn_character : Set.BijOn (fun (φ : characterRing K n G →ₐ[K] K) g => φ (traceFun K n g))
    Set.univ {χ | ∃ ρ : G →* SL(n, K), ∀ g, χ g = (ρ g : Matrix (Fin n) (Fin n) K).trace} := by
  refine ⟨fun φ _ => ?_, fun φ _ ψ _ h => ?_, fun χ ⟨ρ, hρ⟩ => ?_⟩
  · obtain ⟨ρ, hρ⟩ := exists_eq_eval φ
    exact ⟨ρ, fun g => hρ _⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine AlgHom.ext fun f => ?_
      obtain ⟨ρ, hρ⟩ := exists_eq_eval φ
      obtain ⟨σ, hσ⟩ := exists_eq_eval ψ
      rw [hρ, hσ]
      exact congrArg f.1 (MonoidHom.ext fun g => Subtype.ext (Subsingleton.elim _ _))
    have : NeZero n := ⟨hn.ne'⟩
    refine AlgHom.ext_of_adjoin_eq_top TraceFunctions.adjoin_traceFun ?_
    rintro _ ⟨g, rfl⟩
    exact congrFun h g
  · exact ⟨(Pi.evalAlgHom K _ ρ).comp (characterRing K n G).val, Set.mem_univ _,
      funext fun g => (hρ g).symm⟩

end Checks.CharacterPoints
