import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber

/-!
# Lifting relations from a fibre

Let `S = A / I` be flat over `R`. If elements `Gₜ` generate the ideal of the fibre of `S` over a
prime `p`, they can be lifted, up to units, to elements of `I` that generate `I` near any prime of
`S` over `p`. This is the step from a complete intersection in the fibre to a relative one.

See more: Stacks Project, Tag 00SY.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas.Syntomic

/-- An element of `κ(p) ⊗ M` is a multiple of some `1 ⊗ m` by a unit. -/
theorem exists_smul_eq_one_tmul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (p : Ideal R) [p.IsPrime] (x : p.ResidueField ⊗[R] M) :
    ∃ r ∉ p, ∃ m : M, r • x = (1 : p.ResidueField) ⊗ₜ[R] m := by
  induction x with
  | zero => exact ⟨1, p.primeCompl.one_mem, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨r, hr, m, hm⟩ := hx
    obtain ⟨s, hs, n, hn⟩ := hy
    refine ⟨r * s, p.primeCompl.mul_mem hr hs, s • m + r • n, ?_⟩
    rw [smul_add, mul_comm r s, mul_smul, hm, mul_comm s r, mul_smul, hn, tmul_add,
      tmul_smul, tmul_smul]
  | tmul a m =>
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ p) a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hc' : c ∉ p := fun h ↦ nonZeroDivisors.ne_zero hc (Ideal.Quotient.eq_zero_iff_mem.2 h)
    refine ⟨c, hc', b • m, ?_⟩
    rw [← smul_tmul, smul_tmul']
    congr 1
    simp only [Ideal.algebraMap_quotient_residueField_mk, Algebra.smul_def, mul_one]
    exact mul_div_cancel₀ _ fun h ↦ hc' ((Ideal.algebraMap_residueField_eq_zero).1 h)

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]

/-- Relations of a fibre of a flat algebra lift to relations that suffice near a given point. -/
theorem exists_lift_relations [Module.Flat R S] (φ : A →ₐ[R] S) (hφ : Function.Surjective φ)
    (hfg : (RingHom.ker φ).FG) (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    {ι : Type*} (G : ι → p.Fiber A) (hG : Ideal.span (Set.range G) =
      RingHom.ker (Algebra.TensorProduct.map (AlgHom.id p.ResidueField p.ResidueField) φ)) :
    ∃ F : ι → A, (∀ t, φ (F t) = 0) ∧
      ∃ h, φ h ∉ q ∧ ∀ f, φ f = 0 → h * f ∈ Ideal.span (Set.range F) := by
  let κ := p.ResidueField
  let I : Ideal A := RingHom.ker φ
  let i : I →ₗ[R] A := (I.restrictScalars R).subtype
  have hi : Function.Exact i φ.toLinearMap :=
    fun x ↦ ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  have hinj : Function.Injective (i.lTensor κ) :=
    LinearMap.lTensor_injective_of_exact_of_flat φ.toLinearMap hφ i Subtype.val_injective hi κ
  have hex : Function.Exact (i.lTensor κ) (φ.toLinearMap.lTensor κ) := lTensor_exact κ hi hφ
  have hker (x : κ ⊗[R] A) : Algebra.TensorProduct.map (AlgHom.id κ κ) φ x = 0 ↔
      ∃ w, i.lTensor κ w = x := hex x
  choose w hw using fun t ↦ (hker (G t)).1 (hG ▸ Ideal.subset_span ⟨t, rfl⟩ :
    G t ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id κ κ) φ))
  choose r hr F hF using fun t ↦ exists_smul_eq_one_tmul p (w t)
  let J : Ideal A := Ideal.span (Set.range fun t ↦ (F t : A))
  have hJI : J ≤ I := Ideal.span_le.2 (Set.range_subset_iff.2 fun t ↦ (F t).2)
  have hGF (t) : r t • G t = (1 : κ) ⊗ₜ[R] (F t : A) := by
    rw [← hw t, ← map_smul, hF t]
    rfl
  have hspan (x : κ ⊗[R] A) (hx : x ∈ Ideal.span (Set.range G)) :
      ∃ r ∉ p, ∃ g ∈ J, r • x = (1 : κ) ⊗ₜ[R] g := by
    induction hx using Submodule.span_induction with
    | zero => exact ⟨1, p.primeCompl.one_mem, 0, J.zero_mem, by simp⟩
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact ⟨r t, hr t, F t, Ideal.subset_span ⟨t, rfl⟩, hGF t⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr, m, hm, hm'⟩ := hx
      obtain ⟨s, hs, n, hn, hn'⟩ := hy
      refine ⟨r * s, p.primeCompl.mul_mem hr hs, s • m + r • n,
        J.add_mem (J.smul_of_tower_mem s hm) (J.smul_of_tower_mem r hn), ?_⟩
      rw [smul_add, mul_comm r s, mul_smul, hm', mul_comm s r, mul_smul, hn', tmul_add,
        tmul_smul, tmul_smul]
    | smul a x _ hx =>
      obtain ⟨r, hr, m, hm, hm'⟩ := hx
      obtain ⟨s, hs, b, hb⟩ := exists_smul_eq_one_tmul p a
      refine ⟨s * r, p.primeCompl.mul_mem hs hr, b * m, J.mul_mem_left b hm, ?_⟩
      rw [smul_eq_mul, ← smul_mul_smul_comm, hb, hm', Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  let 𝔮 : Ideal A := q.comap φ
  let M := I ⧸ J.submoduleOf I
  have : Module.Finite A I := Module.Finite.of_fg hfg
  have hM : (⟨𝔮, inferInstance⟩ : PrimeSpectrum A) ∉ Module.support A M := by
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
      not_nontrivial_iff_subsingleton]
    change Subsingleton (𝔮.ResidueField ⊗[A] M)
    have hpq (r : R) : algebraMap R 𝔮.ResidueField r = 0 ↔ r ∈ p := by
      rw [IsScalarTower.algebraMap_apply R A, Ideal.algebraMap_residueField_eq_zero,
        Ideal.mem_comap,
        AlgHom.commutes, ← Ideal.mem_comap, ← Ideal.under_def, ← q.over_def p]
    let ψ : κ →ₐ[R] 𝔮.ResidueField := Ideal.ResidueField.liftₐ p (Algebra.ofId R _)
      (fun r hr ↦ (hpq r).2 hr) fun r hr ↦ IsUnit.mk0 _ fun h ↦ hr ((hpq r).1 h)
    let Ψ : κ ⊗[R] I →ₗ[R] 𝔮.ResidueField ⊗[A] M :=
      (TensorProduct.mapOfCompatibleSMul A R R 𝔮.ResidueField M).comp
        (TensorProduct.map ψ.toLinearMap ((J.submoduleOf I).mkQ.restrictScalars R))
    have hΨ (f : I) : Ψ ((1 : κ) ⊗ₜ[R] f) =
        (1 : 𝔮.ResidueField) ⊗ₜ[A] (Submodule.Quotient.mk f : M) := by
      simp [Ψ]
    have h1 (f : I) : (1 : 𝔮.ResidueField) ⊗ₜ[A] (Submodule.Quotient.mk f : M) = 0 := by
      obtain ⟨r, hr, g, hg, h⟩ := hspan ((1 : κ) ⊗ₜ[R] (f : A)) (by
        rw [hG, RingHom.mem_ker, Algebra.TensorProduct.map_tmul,
          show φ f = 0 from f.2, tmul_zero])
      have h0 : (1 : κ) ⊗ₜ[R] (r • f - ⟨g, hJI hg⟩ : I) = 0 := hinj (by
        rw [map_zero, tmul_sub, map_sub, tmul_smul, map_smul]
        exact sub_eq_zero.2 h)
      have h2 := congrArg Ψ h0
      rw [hΨ, map_zero, Submodule.Quotient.mk_sub,
        (Submodule.Quotient.mk_eq_zero (J.submoduleOf I)).2 (show (⟨g, hJI hg⟩ : I) ∈ _ from hg),
        sub_zero, Submodule.Quotient.mk_smul, tmul_smul, ← algebraMap_smul 𝔮.ResidueField] at h2
      exact (smul_eq_zero.1 h2).resolve_left fun h ↦ hr ((hpq r).1 h)
    refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    induction x with
    | zero => rfl
    | add x y hx hy => rw [hx, hy, add_zero]
    | tmul a m =>
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', h1, smul_zero]
  rw [Module.support_eq_zeroLocus] at hM
  obtain ⟨h, hh, hhq⟩ := Set.not_subset.1 hM
  refine ⟨fun t ↦ F t, fun t ↦ (F t).2, h, hhq, fun f hf ↦ ?_⟩
  have := Module.mem_annihilator.1 hh (Submodule.Quotient.mk (⟨f, hf⟩ : I))
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
  exact this

end ComplementaryLemmas.Syntomic
