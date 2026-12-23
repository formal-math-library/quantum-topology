/-
Homology of complexes extended from the integers to the Gaussian integers.
-/
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Homology over the Gaussian integers from homology over the integers

Suppose that every chain of a complex of modules over `ℤ[i]` is, in exactly one way, `β a + i β b`
with chains `a`, `b` of a complex of abelian groups, `β` commuting with the differentials.  Then
the homology of the first complex is that of the second tensored with `ℤ[i]`, and where `β`
respects submodules of chains, so does the isomorphism on the classes of their cycles.

## Main definitions

* `ClarkMorrisonWalker.IsGaussianExtension`: the hypothesis.

## Main results

* `ClarkMorrisonWalker.IsGaussianExtension.exists_homologyEquiv`.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace ClarkMorrisonWalker

universe v w

section elements

variable {R : Type} [CommRing R] {K : CochainComplex (ModuleCat.{w} R) ℤ} {r : ℤ}

/-- A cycle is determined by its chain. -/
theorem iCycles_injective (r : ℤ) : Function.Injective (K.iCycles r) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- A chain killed by the differential is the chain of a cycle. -/
theorem exists_iCycles_eq {x : K.X r} (hx : K.d r (r + 1) x = 0) :
    ∃ z, K.iCycles r z = x := by
  refine ⟨(K.liftCycles (ModuleCat.ofHom (LinearMap.ker (K.d r (r + 1)).hom).subtype) (r + 1)
    (CochainComplex.next ℤ r) (ModuleCat.hom_ext (LinearMap.ext fun y => y.2))).hom ⟨x, hx⟩, ?_⟩
  exact congr($(K.liftCycles_i (ModuleCat.ofHom (LinearMap.ker (K.d r (r + 1)).hom).subtype)
    (r + 1) (CochainComplex.next ℤ r) (ModuleCat.hom_ext (LinearMap.ext fun y => y.2))).hom ⟨x, hx⟩)

/-- The chain of a cycle is killed by the differential. -/
theorem d_iCycles (z : K.cycles r) : K.d r (r + 1) (K.iCycles r z) = 0 :=
  congr($(K.iCycles_d r (r + 1)).hom z)

/-- Every class is that of a cycle. -/
theorem homologyπ_surjective (r : ℤ) : Function.Surjective (K.homologyπ r) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- A cycle has class zero exactly when its chain is a boundary. -/
theorem homologyπ_eq_zero_iff (z : K.cycles r) :
    K.homologyπ r z = 0 ↔ ∃ u : K.X (r - 1), K.d (r - 1) r u = K.iCycles r z := by
  constructor
  · intro hz
    have hexact := ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (K.toCycles (r - 1) r) (K.homologyπ r) (K.toCycles_comp_homologyπ _ _))
      (K.homologyIsCokernel (r - 1) r (CochainComplex.prev ℤ r))
    obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).1 hexact _ hz
    exact ⟨u, (congr($(K.toCycles_i (r - 1) r).hom u)).symm.trans (congrArg (K.iCycles r) hu)⟩
  · rintro ⟨u, hu⟩
    rw [show z = K.toCycles (r - 1) r u from
      iCycles_injective r (hu.symm.trans (congr($(K.toCycles_i (r - 1) r).hom u)).symm)]
    exact congr($(K.toCycles_comp_homologyπ (r - 1) r).hom u)

end elements

/-- A Gaussian integer is its real part plus its imaginary part times `i`. -/
theorem gaussian_eq_add_mul (c : GaussianInt) :
    c = (c.re : GaussianInt) + c.im • (⟨0, 1⟩ : GaussianInt) := by
  ext <;> simp

variable (K : CochainComplex (ModuleCat.{v} ℤ) ℤ)
  (K' : CochainComplex (ModuleCat.{w} GaussianInt) ℤ)

/-- Additive maps of chains, commuting with the differentials, that write every chain of the
second complex in exactly one way as `β a + i β b`. -/
structure IsGaussianExtension (β : ∀ r, K.X r →+ K'.X r) : Prop where
  /-- The differentials agree. -/
  d_apply : ∀ r r' x, r + 1 = r' → K'.d r r' (β r x) = β r' (K.d r r' x)
  /-- Every chain is of the form. -/
  exists_eq : ∀ r y, ∃ a b, β r a + (⟨0, 1⟩ : GaussianInt) • β r b = y
  /-- In one way. -/
  eq_zero : ∀ r a b, β r a + (⟨0, 1⟩ : GaussianInt) • β r b = 0 → a = 0 ∧ b = 0

namespace IsGaussianExtension

variable {K K'} {β : ∀ r, K.X r →+ K'.X r} (hβ : IsGaussianExtension K K' β)

include hβ in
/-- The differential of `β a + i β b`. -/
theorem d_add (r r' : ℤ) (hr : r + 1 = r') (a b : K.X r) :
    K'.d r r' (β r a + (⟨0, 1⟩ : GaussianInt) • β r b) =
      β r' (K.d r r' a) + (⟨0, 1⟩ : GaussianInt) • β r' (K.d r r' b) := by
  rw [map_add, map_smul, hβ.d_apply r r' a hr, hβ.d_apply r r' b hr]

include hβ in
/-- The map that `β` induces on homology. -/
theorem exists_homologyMap (r : ℤ) : ∃ h : K.homology r →+ K'.homology r,
    ∀ z z', K'.iCycles r z' = β r (K.iCycles r z) → h (K.homologyπ r z) = K'.homologyπ r z' := by
  have hex : ∀ z : K.cycles r, ∃ z' : K'.cycles r, K'.iCycles r z' = β r (K.iCycles r z) :=
    fun z => exists_iCycles_eq (by
      rw [hβ.d_apply r (r + 1) _ rfl, d_iCycles, map_zero])
  choose c hc using hex
  have hwell : ∀ z, K.homologyπ r z = 0 → K'.homologyπ r (c z) = 0 := fun z hz => by
    obtain ⟨u, hu⟩ := (homologyπ_eq_zero_iff z).1 hz
    exact (homologyπ_eq_zero_iff _).2
      ⟨β (r - 1) u, by rw [hβ.d_apply _ _ _ (sub_add_cancel r 1), hu, hc]⟩
  let g : K.cycles r →+ K'.homology r :=
    AddMonoidHom.mk' (fun z => K'.homologyπ r (c z)) fun z z' => by
      rw [← map_add]
      refine congrArg (K'.homologyπ r) (iCycles_injective r ?_)
      simp only [hc, map_add]
  refine ⟨AddMonoidHom.mk' (fun x => g (Function.surjInv (homologyπ_surjective r) x)) fun x y => ?_,
    fun z z' hz => ?_⟩
  · rw [← map_add, ← sub_eq_zero, ← map_sub]
    refine hwell _ ?_
    simp [map_sub, Function.surjInv_eq (homologyπ_surjective r)]
  · show g (Function.surjInv (homologyπ_surjective r) (K.homologyπ r z)) = _
    have : z' = c z := iCycles_injective r (hz.trans (hc z).symm)
    subst this
    show _ = g z
    rw [← sub_eq_zero, ← map_sub]
    exact hwell _ (by simp [map_sub, Function.surjInv_eq (homologyπ_surjective r)])

omit hβ in
/-- Every tensor is `1 ⊗ a + i ⊗ b`. -/
theorem exists_tensor_eq {M : Type v} [AddCommGroup M] [Module ℤ M] (t : GaussianInt ⊗[ℤ] M) :
    ∃ a b : M, t = (1 : GaussianInt) ⊗ₜ a + (⟨0, 1⟩ : GaussianInt) ⊗ₜ b := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul c m =>
    refine ⟨c.re • m, c.im • m, ?_⟩
    have e : ∀ (n : ℤ) (a : GaussianInt), a ⊗ₜ[ℤ] (n • m) = (n • a) ⊗ₜ[ℤ] m := fun n a =>
      (map_zsmul (TensorProduct.mk ℤ GaussianInt M a) n m).trans
        (map_zsmul ((TensorProduct.mk ℤ GaussianInt M).flip m) n a).symm
    rw [e, e, ← TensorProduct.add_tmul]
    exact congrArg (· ⊗ₜ m) ((gaussian_eq_add_mul c).trans (by simp))
  | add s t hs ht =>
    obtain ⟨a, b, rfl⟩ := hs
    obtain ⟨a', b', rfl⟩ := ht
    exact ⟨a + a', b + b', by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩

include hβ in
/-- **The homology is that over the integers tensored with the Gaussian integers**, the classes
of the cycles in corresponding submodules corresponding. -/
theorem exists_homologyEquiv (r : ℤ) :
    ∃ E : GaussianInt ⊗[ℤ] K.homology r ≃ₗ[GaussianInt] K'.homology r,
      (∀ z z', K'.iCycles r z' = β r (K.iCycles r z) →
        E (1 ⊗ₜ K.homologyπ r z) = K'.homologyπ r z') ∧
      ∀ (N : Submodule ℤ (K.X r)) (N' : Submodule GaussianInt (K'.X r)),
        (∀ a b, β r a + (⟨0, 1⟩ : GaussianInt) • β r b ∈ N' ↔ a ∈ N ∧ b ∈ N) →
          (((N.comap (K.iCycles r).hom).map (K.homologyπ r).hom).baseChange GaussianInt).map
              E.toLinearMap =
            (N'.comap (K'.iCycles r).hom).map (K'.homologyπ r).hom := by
  obtain ⟨h, hh⟩ := hβ.exists_homologyMap r
  let f : GaussianInt ⊗[ℤ] K.homology r →ₗ[GaussianInt] K'.homology r :=
    LinearMap.liftBaseChange GaussianInt
      { toFun := h, map_add' := map_add h,
        map_smul' := fun n x => by simpa using map_intCast_smul h ℤ ℤ n x }
  have hf : ∀ c x, f (c ⊗ₜ x) = c • h x := fun c x => by simp [f]
  -- the chain of a combination of classes
  have hcomb : ∀ z w z',
      K'.iCycles r z' = β r (K.iCycles r z) + (⟨0, 1⟩ : GaussianInt) • β r (K.iCycles r w) →
      f ((1 : GaussianInt) ⊗ₜ K.homologyπ r z + (⟨0, 1⟩ : GaussianInt) ⊗ₜ K.homologyπ r w) =
        K'.homologyπ r z' := by
    intro z w z' hz'
    obtain ⟨z₁, hz₁⟩ := exists_iCycles_eq (x := β r (K.iCycles r z))
      (by rw [hβ.d_apply r (r + 1) _ rfl, d_iCycles, map_zero])
    obtain ⟨w₁, hw₁⟩ := exists_iCycles_eq (x := β r (K.iCycles r w))
      (by rw [hβ.d_apply r (r + 1) _ rfl, d_iCycles, map_zero])
    rw [map_add, hf, hf, one_smul, hh z z₁ hz₁, hh w w₁ hw₁, ← map_smul, ← map_add]
    exact congrArg _ (iCycles_injective r (by rw [hz', map_add, map_smul, hz₁, hw₁]))
  -- cycles split
  have hsplit : ∀ z' : K'.cycles r, ∃ z w : K.cycles r,
      K'.iCycles r z' = β r (K.iCycles r z) + (⟨0, 1⟩ : GaussianInt) • β r (K.iCycles r w) := by
    intro z'
    obtain ⟨a, b, hab⟩ := hβ.exists_eq r (K'.iCycles r z')
    have hd := d_iCycles z'
    rw [← hab, hβ.d_add r (r + 1) rfl] at hd
    obtain ⟨ha, hb⟩ := hβ.eq_zero _ _ _ hd
    obtain ⟨z, rfl⟩ := exists_iCycles_eq ha
    obtain ⟨w, rfl⟩ := exists_iCycles_eq hb
    exact ⟨z, w, hab.symm⟩
  have hbij : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun t ht => ?_, fun x => ?_⟩
    · obtain ⟨a, b, rfl⟩ := exists_tensor_eq t
      obtain ⟨z, rfl⟩ := homologyπ_surjective r a
      obtain ⟨w, rfl⟩ := homologyπ_surjective r b
      obtain ⟨z', hz'⟩ := exists_iCycles_eq
        (x := β r (K.iCycles r z) + (⟨0, 1⟩ : GaussianInt) • β r (K.iCycles r w))
        (by rw [hβ.d_add r (r + 1) rfl, d_iCycles, d_iCycles, map_zero, smul_zero, add_zero])
      rw [hcomb z w z' hz'] at ht
      obtain ⟨u, hu⟩ := (homologyπ_eq_zero_iff z').1 ht
      obtain ⟨p, q, rfl⟩ := hβ.exists_eq (r - 1) u
      rw [hβ.d_add _ _ (sub_add_cancel r 1), hz', ← sub_eq_zero, add_sub_add_comm, ← smul_sub,
        ← map_sub, ← map_sub] at hu
      obtain ⟨hp, hq⟩ := hβ.eq_zero _ _ _ hu
      rw [(homologyπ_eq_zero_iff z).2 ⟨p, sub_eq_zero.1 hp⟩,
        (homologyπ_eq_zero_iff w).2 ⟨q, sub_eq_zero.1 hq⟩]
      simp
    · obtain ⟨z', rfl⟩ := homologyπ_surjective r x
      obtain ⟨z, w, hzw⟩ := hsplit z'
      exact ⟨_, hcomb z w z' hzw⟩
  refine ⟨LinearEquiv.ofBijective f hbij, fun z z' hz => ?_, fun N N' hN => le_antisymm ?_ ?_⟩
  · exact (hf 1 _).trans ((one_smul _ _).trans (hh z z' hz))
  · rw [Submodule.baseChange_eq_span, Submodule.map_span_le]
    rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨z₁, hz₁⟩ := exists_iCycles_eq (x := β r (K.iCycles r z))
      (by rw [hβ.d_apply r (r + 1) _ rfl, d_iCycles, map_zero])
    refine ⟨z₁, ?_, ((hf 1 _).trans ((one_smul _ _).trans (hh z z₁ hz₁))).symm⟩
    show K'.iCycles r z₁ ∈ N'
    have := (hN (K.iCycles r z) 0).2 ⟨hz, zero_mem _⟩
    rwa [map_zero, smul_zero, add_zero, ← hz₁] at this
  · rintro _ ⟨z', hz', rfl⟩
    obtain ⟨z, w, hzw⟩ := hsplit z'
    have hmem : K'.iCycles r z' ∈ N' := hz'
    rw [hzw] at hmem
    obtain ⟨hz, hw⟩ := (hN _ _).1 hmem
    refine ⟨_, add_mem (Submodule.tmul_mem_baseChange_of_mem 1 ⟨z, hz, rfl⟩)
      (Submodule.tmul_mem_baseChange_of_mem (⟨0, 1⟩ : GaussianInt) ⟨w, hw, rfl⟩), hcomb z w z' hzw⟩

end IsGaussianExtension

end ClarkMorrisonWalker
