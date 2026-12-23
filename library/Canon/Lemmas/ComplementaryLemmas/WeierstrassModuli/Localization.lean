import Canon.AlgebraicGeometry.Spectral.Moduli.Deformation
import Canon.Lemmas.ComplementaryLemmas.WeierstrassModuli.Fibred
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Localisation of line bundles and of their powers

Let `S` be the localisation of `R` away from `c`, and let `L → M` be a semilinear map of line
bundles whose image generates `M`. Then `M` and the symmetric algebra of `M` are the localisations
of `L` and of the symmetric algebra of `L`.
-/

universe u

noncomputable section

namespace ComplementaryLemmas.LineBundle

open TensorProduct

variable {R S L M : Type u} [CommRing R] [CommRing S] [AddCommGroup L] [AddCommGroup M]
  [Module R L] [Module S M] [Module.Invertible R L] [Module.Invertible S M] {f : R →+* S} {c : R}
  (hf : letI := f.toAlgebra; IsLocalization.Away c S) {g : L →+ M}
  (h : ∀ r x, g (r • x) = f r • g x) (hg : Submodule.span S (Set.range g) = ⊤)

include hf h hg

/-- The line bundle over the localisation is the localisation of the line bundle. -/
theorem isLocalizedModule_line :
    (∀ y, ∃ (k : ℕ) (x : L), g x = f c ^ k • y) ∧ ∀ x, g x = 0 → ∃ k : ℕ, c ^ k • x = 0 := by
  let := f.toAlgebra
  let := Module.compHom M f
  have : IsScalarTower R S M := ⟨fun r s x => mul_smul (f r) s x⟩
  let G : L →ₗ[R] M := { g with map_smul' := h }
  have hG : Function.Surjective (G.liftBaseChange S) := by
    refine LinearMap.range_eq_top.1 (top_unique (hg.ge.trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨x, rfl⟩
    exact ⟨1 ⊗ₜ x, (LinearMap.liftBaseChange_tmul ..).trans (one_smul ..)⟩
  have : IsLocalizedModule.Away c G := (isLocalizedModule_iff_isBaseChange _ S G).2 <| .of_equiv
    (.ofBijective _ (Module.Invertible.bijective_of_surjective hG))
    fun x => (LinearMap.liftBaseChange_tmul ..).trans (one_smul ..)
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨x, _, k, rfl⟩, hx⟩ := IsLocalizedModule.surj (.powers c) G y
    exact ⟨k, x, hx.symm.trans (congrArg (· • y) (map_pow f c k))⟩
  · obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (.powers c) G).1 hx
    exact ⟨k, hk⟩

/-- Elements of the powers over the localisation are fractions. -/
theorem exists_mem_power {n : ℕ} {q : SymmetricAlgebra S M} (hq : q ∈ power S M n) :
    ∃ k : ℕ, ∃ p ∈ power R L n, map f g h p = f c ^ k • q := by
  induction hq using Submodule.pow_induction_on_left' with
  | algebraMap s =>
    let := f.toAlgebra
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj c s
    refine ⟨k, algebraMap R _ a, Submodule.algebraMap_mem _, ?_⟩
    rw [map_algebraMap, ← show _ = f a from ha, map_mul, map_pow, mul_comm, Algebra.smul_def,
      map_pow]
    rfl
  | add x y i _ _ hx hy =>
    obtain ⟨k, p, hp, hpx⟩ := hx
    obtain ⟨l, q, hq, hqy⟩ := hy
    refine ⟨k + l, c ^ l • p + c ^ k • q,
      add_mem (Submodule.smul_mem _ _ hp) (Submodule.smul_mem _ _ hq), ?_⟩
    simp only [Algebra.smul_def] at hpx hqy ⊢
    rw [map_add, map_mul, map_mul, hpx, hqy, map_algebraMap, map_algebraMap]
    simp only [map_pow]
    ring
  | mem_mul m hm i x _ hx =>
    obtain ⟨y, rfl⟩ := hm
    obtain ⟨k, p, hp, hpx⟩ := hx
    obtain ⟨l, z, hz⟩ := (isLocalizedModule_line hf h hg).1 y
    refine ⟨l + k, SymmetricAlgebra.ι R L z * p, ?_, ?_⟩
    · rw [power, pow_succ']
      exact Submodule.mul_mem_mul ⟨_, rfl⟩ hp
    · rw [map_mul, map_ι, hz, hpx, map_smul, pow_add, smul_mul_smul_comm]

/-- An element of the symmetric algebra that is zero over the localisation is killed by a power of
`c`. -/
theorem exists_pow_smul_eq_zero {p : SymmetricAlgebra R L} (hp : map f g h p = 0) :
    ∃ k : ℕ, c ^ k • p = 0 := by
  let := f.toAlgebra
  let A := SymmetricAlgebra R L
  let T := Localization.Away (algebraMap R A c)
  let k : S →+* T := IsLocalization.Away.lift c (g := (algebraMap A T).comp (algebraMap R A))
    (IsLocalization.Away.algebraMap_isUnit (algebraMap R A c))
  have hk (r : R) : k (f r) = algebraMap A T (algebraMap R A r) := IsLocalization.Away.lift_eq ..
  obtain ⟨q, ⟨hq, hq'⟩, -⟩ := existsUnique_line h hg k
    ((algebraMap A T).toAddMonoidHom.comp (SymmetricAlgebra.ι R L).toAddMonoidHom) fun r x => by
      change algebraMap A T (SymmetricAlgebra.ι R L (r • x)) =
        k (f r) * algebraMap A T (SymmetricAlgebra.ι R L x)
      rw [hk, map_smul, Algebra.smul_def, map_mul]
  let := k.toAlgebra
  let ψ : SymmetricAlgebra S M →ₐ[S] T := SymmetricAlgebra.lift { q with map_smul' := hq }
  have e : ψ.toRingHom.comp (map f g h) = algebraMap A T := hom_ext
    (fun r => (congrArg ψ (map_algebraMap h r)).trans ((ψ.commutes _).trans (hk r)))
    fun x => (congrArg ψ (map_ι h x)).trans ((SymmetricAlgebra.lift_ι_apply _ _).trans
      (DFunLike.congr_fun hq' x))
  have h0 : algebraMap A T p = 0 := by
    rw [← e]
    exact (congrArg ψ hp).trans (map_zero ψ)
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (.powers (algebraMap R A c)) T p).1 h0
  refine ⟨n, ?_⟩
  rw [Algebra.smul_def, map_pow]
  exact hn

end ComplementaryLemmas.LineBundle
