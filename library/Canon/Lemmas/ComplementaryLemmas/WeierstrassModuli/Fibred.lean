import Mathlib.RingTheory.PicardGroup

/-!
# Semilinear maps of line bundles

A map of line bundles `S ⊗ L → M` that is onto is universal among the semilinear maps from `L`.
-/

universe u

noncomputable section

namespace ComplementaryLemmas.LineBundle

open TensorProduct

variable {R S T L M N : Type u} [CommRing R] [CommRing S] [CommRing T] [AddCommGroup L]
  [AddCommGroup M] [AddCommGroup N] [Module R L] [Module S M] [Module T N]

/-- A map of line bundles `S ⊗ L → M` that is onto is universal among the semilinear maps. -/
theorem existsUnique_line [Module.Invertible R L] [Module.Invertible S M] {f : R →+* S}
    {g : L →+ M} (h : ∀ r x, g (r • x) = f r • g x) (hg : Submodule.span S (Set.range g) = ⊤)
    (k : S →+* T) (p : L →+ N) (hp : ∀ r x, p (r • x) = k (f r) • p x) :
    ∃! q : M →+ N, (∀ s y, q (s • y) = k s • q y) ∧ q.comp g = p := by
  let := f.toAlgebra
  let := Module.compHom M f
  let := Module.compHom N k
  let := Module.compHom N (k.comp f)
  have : IsScalarTower R S M := ⟨fun r s x => mul_smul (f r) s x⟩
  have : IsScalarTower R S N := ⟨fun r s x => by
    change k (f r * s) • x = k (f r) • k s • x
    rw [map_mul, mul_smul]⟩
  let G : L →ₗ[R] M := { g with map_smul' := h }
  let P : L →ₗ[R] N := { p with map_smul' := hp }
  have h1 (x : L) : G.liftBaseChange S (1 ⊗ₜ x) = g x := by
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  have hG : Function.Surjective (G.liftBaseChange S) := by
    refine LinearMap.range_eq_top.1 (top_unique (hg.ge.trans (Submodule.span_le.2 ?_)))
    rintro _ ⟨x, rfl⟩
    exact ⟨_, h1 x⟩
  let e := LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective hG)
  let q : M →ₗ[S] N := P.liftBaseChange S ∘ₗ e.symm.toLinearMap
  have hq (x : L) : q (g x) = p x := by
    rw [← h1, LinearMap.comp_apply, LinearEquiv.coe_coe,
      show G.liftBaseChange S (1 ⊗ₜ x) = e (1 ⊗ₜ x) from rfl, e.symm_apply_apply,
      LinearMap.liftBaseChange_tmul, one_smul]
    rfl
  refine ⟨q.toAddMonoidHom, ⟨fun s y => q.map_smul s y, AddMonoidHom.ext hq⟩, ?_⟩
  rintro q' ⟨hs, hq'⟩
  let Q : M →ₗ[S] N := { q' with map_smul' := hs }
  have hQ : Q = q := LinearMap.ext_on_range hg fun x => (DFunLike.congr_fun hq' x).trans (hq x).symm
  exact AddMonoidHom.ext fun y => DFunLike.congr_fun hQ y

end ComplementaryLemmas.LineBundle
