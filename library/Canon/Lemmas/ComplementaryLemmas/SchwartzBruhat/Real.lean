/-
The Schwartz–Bruhat space of a real vector space.
-/
import Canon.NumberTheory.Automorphic.SchwartzBruhat
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Schwartz–Bruhat functions on real vector spaces

On a finite-dimensional real vector space the Schwartz–Bruhat functions are the Schwartz functions.

## Main definitions

* `ComplementaryLemmas.schwartzMapEquiv`

## Main results

* `ComplementaryLemmas.mem_schwartzBruhat_iff_exists_schwartzMap`
-/

open scoped SchwartzMap

noncomputable section

namespace ComplementaryLemmas

/-- An open continuous homomorphism of an open subgroup of a real vector space onto `ℝⁿ` with
compact kernel is an isomorphism of vector spaces, defined everywhere. -/
theorem exists_continuousLinearEquiv_of_isOpen {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {H : AddSubgroup V} (hH : IsOpen (H : Set V)) {n : ℕ}
    {π : H →+ EuclideanSpace ℝ (Fin n)} (hπ : IsOpenQuotientMap π)
    (hc : IsCompact (π.ker : Set H)) :
    ∃ e : V ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∀ x, ∃ h : x ∈ H, π ⟨x, h⟩ = e x := by
  have htop (x : V) : x ∈ H := by
    have h : (H : Set V) = Set.univ :=
      IsClopen.eq_univ ⟨OpenAddSubgroup.isClosed ⟨H, hH⟩, hH⟩ ⟨0, H.zero_mem⟩
    exact Set.eq_univ_iff_forall.1 h x
  let ι : V →+ H := ⟨⟨fun x => ⟨x, htop x⟩, rfl⟩, fun _ _ => rfl⟩
  have hι : Continuous ι := continuous_id.subtype_mk _
  let L : V →L[ℝ] EuclideanSpace ℝ (Fin n) := (π.comp ι).toRealLinearMap (hπ.continuous.comp hι)
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => by_contra fun hv0 => ?_
    have hb : Bornology.IsBounded (Subtype.val '' (π.ker : Set H)) :=
      (hc.image continuous_subtype_val).isBounded
    obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hb
    obtain ⟨k, hk⟩ := exists_nat_gt (r / ‖v‖)
    have hkv := hr _ ⟨ι ((k : ℝ) • v), show L ((k : ℝ) • v) = 0 by rw [map_smul, hv, smul_zero],
      rfl⟩
    change ‖(k : ℝ) • v‖ ≤ r at hkv
    rw [norm_smul, Real.norm_natCast, ← le_div_iff₀ (norm_pos_iff.2 hv0)] at hkv
    exact hk.not_ge hkv
  have hsurj : Function.Surjective L := fun y => by
    obtain ⟨x, rfl⟩ := hπ.surjective y
    exact ⟨x, rfl⟩
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
    fun x => ⟨htop x, rfl⟩⟩

/-- **On a real vector space the Schwartz–Bruhat functions are the Schwartz functions.** -/
theorem mem_schwartzBruhat_iff_exists_schwartzMap {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : V → ℂ} :
    f ∈ schwartzBruhat V ↔ ∃ φ : 𝓢(V, ℂ), φ = f := by
  refine ⟨fun hf => ?_, ?_⟩
  · let S : Submodule ℂ (V → ℂ) :=
      { carrier := {f | ∃ φ : 𝓢(V, ℂ), φ = f}
        zero_mem' := ⟨0, rfl⟩
        add_mem' := fun ⟨φ, hφ⟩ ⟨ψ, hψ⟩ => ⟨φ + ψ, by rw [← hφ, ← hψ]; rfl⟩
        smul_mem' := fun c _ ⟨φ, hφ⟩ => ⟨c • φ, by rw [← hφ]; rfl⟩ }
    suffices h : schwartzBruhat V ≤ S from h hf
    refine Submodule.span_le.2 ?_
    rintro f ⟨a, H, n, π, φ, hH, hπ, hc, hf, -⟩
    obtain ⟨e, he⟩ := exists_continuousLinearEquiv_of_isOpen hH hπ hc
    refine ⟨SchwartzMap.compSubConstCLM ℂ a (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ),
      funext fun x => ?_⟩
    obtain ⟨h, hx⟩ := he (x - a)
    rw [SchwartzMap.compSubConstCLM_apply]
    change φ (e (x - a)) = f x
    rw [← hx, ← hf]
    exact congrArg f (add_sub_cancel a x)
  · rintro ⟨φ, rfl⟩
    let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := toEuclidean
    let t : (⊤ : AddSubgroup V) ≃ₜ V := Homeomorph.Set.univ V
    let π : (⊤ : AddSubgroup V) →+ EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
      e.toLinearMap.toAddMonoidHom.comp (⊤ : AddSubgroup V).subtype
    have h0 : (π.ker : Set (⊤ : AddSubgroup V)) = {0} :=
      Set.ext fun x => ⟨fun hx => Subtype.ext (e.injective (Eq.trans hx (map_zero e).symm)),
        fun hx => (congrArg π hx).trans (map_zero π)⟩
    refine Submodule.subset_span ⟨0, ⊤, _, π,
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm φ, isOpen_univ,
      e.toHomeomorph.isOpenQuotientMap.comp t.isOpenQuotientMap, ?_, fun x => ?_,
      fun x hx => absurd trivial hx⟩
    · rw [h0]
      exact isCompact_singleton
    · rw [zero_add]
      exact congrArg φ (e.symm_apply_apply x).symm

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Schwartz functions of a real vector space as members of its Schwartz–Bruhat space. -/
def schwartzMapEquiv : 𝓢(V, ℂ) ≃ₗ[ℂ] schwartzBruhat V :=
  LinearEquiv.ofBijective
    { toFun φ := ⟨φ, mem_schwartzBruhat_iff_exists_schwartzMap.2 ⟨φ, rfl⟩⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    ⟨fun _ _ h => DFunLike.coe_injective (congrArg Subtype.val h), fun f =>
      (mem_schwartzBruhat_iff_exists_schwartzMap.1 f.2).imp fun _ h => Subtype.ext h⟩

variable {V}

theorem coe_schwartzMapEquiv (φ : 𝓢(V, ℂ)) : (schwartzMapEquiv V φ : V → ℂ) = φ := rfl

theorem coe_schwartzMapEquiv_symm (f : schwartzBruhat V) :
    ((schwartzMapEquiv V).symm f : V → ℂ) = f :=
  congrArg Subtype.val ((schwartzMapEquiv V).apply_symm_apply f)

end ComplementaryLemmas

end
