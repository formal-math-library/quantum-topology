import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DualityKernel

/-!
# Duality commutes with the pushforward along a slice

For a finite module `N` over the operators of a slice of codimension `s`, the extensions of degree
`s + q` of its pushforward by the operators are the pushforward along the transposed slice of the
extensions of degree `q` of `N` by the operators of the slice.

## Main results

* `DifferentialFrame.Slice.exists_kernel_dualExt_equiv`: on the kernels, for supported modules.
* `DifferentialFrame.Slice.exists_dualExt_pushforward_equiv`: for pushforwards.
-/

noncomputable section

universe u

open CategoryTheory Abelian FilteredAlgebra ClassicalLanglands.SixOperations Function

namespace LinearMap

/-- Quotients of isomorphic modules by corresponding kernels are isomorphic. -/
theorem nonempty_equiv_of_map_ker {A : Type*} [Ring A] {V V' W W' : Type*} [AddCommGroup V]
    [Module A V] [AddCommGroup V'] [Module A V'] [AddCommGroup W] [Module A W] [AddCommGroup W']
    [Module A W'] {f : V →ₗ[A] W} {f' : V' →ₗ[A] W'} (hf : Surjective f) (hf' : Surjective f')
    (e : V ≃ₗ[A] V') (he : (LinearMap.ker f).map e.toLinearMap = LinearMap.ker f') :
    Nonempty (W ≃ₗ[A] W') :=
  ⟨(f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.Quotient.equiv _ _ e he).trans (f'.quotKerEquivOfSurjective hf'))⟩

end LinearMap

namespace DifferentialFrame.Slice

variable {R D R₀ D₀ : Type u} [CommRing R] [Ring D] [CommRing R₀] [Ring D₀] {r s : ℕ}
  {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r} (S : Φ.Slice Φ₀)
  {M : Type u} [AddCommGroup M] [Module D M]

variable [Algebra ℚ R]

/-- A kernel of a sum of copies of the quotient by the coordinates is free. -/
theorem bijective_linearCombination_coordBasis (m : ℕ) :
    Bijective (Fintype.linearCombination D₀ (S.coordBasis (m := m))) := by
  classical
  refine ⟨fun a b hab => funext fun l => ?_, ?_⟩
  · have h := congrArg (S.restrictHom (LinearMap.proj l)) hab
    simp only [Fintype.linearCombination_apply, map_sum, map_smul] at h
    have hk : ∀ k, S.restrictHom (LinearMap.proj l) (S.coordBasis k) =
        if k = l then S.quotientGenerator else 0 := fun k => by
      refine Subtype.ext ?_
      rcases eq_or_ne k l with rfl | hk
      · rw [if_pos rfl]
        exact Pi.single_eq_same (M := fun _ => S.CoordQuotient) k _
      · rw [if_neg hk]
        exact Pi.single_eq_of_ne (M := fun _ => S.CoordQuotient) hk.symm _
    simp only [hk, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact S.bijective_smul_quotientGenerator.1 h
  · rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, S.span_range_coordBasis]

/-- The kernels of a presentation by sums of copies of the quotient by the coordinates. -/
theorem shortExact_kernelSequence {m : ℕ} {π : (Fin m → S.CoordQuotient) →ₗ[D] M}
    (hπ : Surjective π) : (kerSequence (S.restrictHom π)).ShortExact :=
  shortExact_kerSequence
    (S.restrictHom_surjective (S.isTorsion_pi fun _ => S.isTorsion_quotient) hπ)

omit [Algebra ℚ R] in
/-- The kernel of the map of kernels is the kernel in the kernel. -/
def kernelKerEquiv {N : Type u} [AddCommGroup N] [Module D N] (f : M →ₗ[D] N) :
    S.kernel (LinearMap.ker f) ≃ₗ[D₀] LinearMap.ker (S.restrictHom f) :=
  LinearEquiv.ofBijective
    ((S.restrictHom (LinearMap.ker f).subtype).codRestrict _ fun u =>
      LinearMap.mem_ker.2 (Subtype.ext (LinearMap.mem_ker.1 u.1.2)))
    ⟨fun _ _ h => S.restrictHom_injective Subtype.val_injective (congrArg Subtype.val h),
      fun v => ⟨⟨⟨v.1.1, congrArg Subtype.val v.2⟩, fun j => Subtype.ext (v.1.2 j)⟩,
        Subtype.ext (Subtype.ext rfl)⟩⟩

variable [IsNoetherianRing R]

omit [IsNoetherianRing R] in
theorem subsingleton_dualExt_kernel_pi (m q : ℕ) :
    Subsingleton (DualExt.{u} (ModuleCat.of D₀ (S.kernel (Fin m → S.CoordQuotient))) (q + 1)) := by
  have : Module.Projective D₀ (S.kernel (Fin m → S.CoordQuotient)) :=
    Module.Projective.of_equiv
      (LinearEquiv.ofBijective _ (S.bijective_linearCombination_coordBasis m))
  have : Projective (ModuleCat.of D₀ (S.kernel (Fin m → S.CoordQuotient))) :=
    ModuleCat.projective_of_categoryTheory_projective _
  exact subsingleton_of_forall_eq 0 fun x => Ext.eq_zero_of_projective x

/-- The kernel of the extensions in the codimension is the dual of the kernel, in degree `0`. -/
def kernelDualEquiv [Module.Finite D M] (h : S.IsTorsion M) :
    S.transpose.kernel (DualExt.{u} (ModuleCat.of D M) s) ≃ₗ[D₀ᵐᵒᵖ]
      DualExt.{u} (ModuleCat.of D₀ (S.kernel M)) 0 :=
  (LinearEquiv.ofBijective (S.dualPairing M) (S.dualPairing_bijective h)).trans
    (dualExtZeroEquiv (ModuleCat.of D₀ (S.kernel M)))

/-- One step along a presentation: an isomorphism for the relations matching the images of the
free part gives one for the module, a degree higher. -/
theorem exists_kernel_dualExt_equiv_succ [Module.Finite D M] {m : ℕ}
    {π : (Fin m → S.CoordQuotient) →ₗ[D] M} (hπ : Surjective π) {p p' q : ℕ} (hp : 1 + p = p')
    (hs : s < p')
    (e : S.transpose.kernel (DualExt.{u} (ModuleCat.of D (LinearMap.ker π)) p) ≃ₗ[D₀ᵐᵒᵖ]
      DualExt.{u} (ModuleCat.of D₀ (LinearMap.ker (S.restrictHom π))) q)
    (he : (LinearMap.range (S.dualKernelMap (LinearMap.ker π).subtype p)).map e.toLinearMap =
      LinearMap.range (dualExtMap.{u}
        (ModuleCat.ofHom (LinearMap.ker (S.restrictHom π)).subtype) q)) :
    Nonempty (S.transpose.kernel (DualExt.{u} (ModuleCat.of D M) p') ≃ₗ[D₀ᵐᵒᵖ]
      DualExt.{u} (ModuleCat.of D₀ (S.kernel M)) (q + 1)) := by
  have := S.finite_ker_pi π
  have hSeq := shortExact_kerSequence hπ
  have hSeq₀ := S.shortExact_kernelSequence hπ
  have hFin : Module.Finite D (Fin m → S.CoordQuotient) := inferInstance
  let δ := dualExtDelta.{u} hSeq hp
  refine LinearMap.nonempty_equiv_of_map_ker
    (f := S.transpose.restrictHom δ) (f' := dualExtDelta.{u} hSeq₀ (add_comm 1 q))
    (S.transpose.restrictHom_surjective (S.isTorsion_dualExt p (S.isTorsion_ker_pi π))
      (dualExtDelta_surjective hSeq hp (S.subsingleton_dualExt_pi m hs.ne')))
    (dualExtDelta_surjective hSeq₀ _ (S.subsingleton_dualExt_kernel_pi m q)) e ?_
  rw [LinearMap.exact_iff.1 (S.transpose.restrictHom_exact
      (S.isTorsion_dualExt p (S.isTorsion_pi fun _ => S.isTorsion_quotient))
      (dualExtMap_delta_exact hSeq hp)),
    LinearMap.exact_iff.1 (dualExtMap_delta_exact hSeq₀ (add_comm 1 q))]
  exact he

/-- **Duality commutes with Kashiwara's equivalence.** The kernel of the extensions of degree
`s + q` of a finite supported module is the module of extensions of degree `q` of the kernel. -/
theorem exists_kernel_dualExt_equiv : ∀ (q : ℕ) {M : Type u} [AddCommGroup M] [Module D M]
    [Module.Finite D M], S.IsTorsion M →
      Nonempty (S.transpose.kernel (DualExt.{u} (ModuleCat.of D M) (s + q)) ≃ₗ[D₀ᵐᵒᵖ]
        DualExt.{u} (ModuleCat.of D₀ (S.kernel M)) q) := by
  intro q
  induction q with
  | zero => exact fun h => ⟨S.kernelDualEquiv h⟩
  | succ q ih =>
    intro M _ _ _ h
    obtain ⟨m, π, hπ⟩ := S.exists_surjective_ofKernel h
    have := S.finite_ker_pi π
    have hL := S.isTorsion_ker_pi π
    have hF : S.IsTorsion (Fin m → S.CoordQuotient) := S.isTorsion_pi fun _ => S.isTorsion_quotient
    let c := dualExtCongr.{u} (S.kernelKerEquiv π).toModuleIso
    rcases q with _ | q
    · refine S.exists_kernel_dualExt_equiv_succ (p := s) (q := 0) hπ (by omega) (by omega)
        ((S.kernelDualEquiv hL).trans (c 0).symm) ?_
      have key : ∀ y, ((S.kernelDualEquiv hL).trans (c 0).symm)
          (S.dualKernelMap (LinearMap.ker π).subtype s y) =
          dualExtMap.{u} (ModuleCat.ofHom (LinearMap.ker (S.restrictHom π)).subtype) 0
            (S.kernelDualEquiv hF y) := fun y => by
        rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
        refine Eq.trans ?_ ((dualExtMap_comp _ _ _).trans rfl)
        simp only [kernelDualEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
          dualPairing_dualKernelMap]
        exact (dualExtMap_dualExtZeroEquiv ((S.kernelKerEquiv π).toModuleIso.hom ≫
          ModuleCat.ofHom (LinearMap.ker (S.restrictHom π)).subtype) _).symm
      refine le_antisymm (Submodule.map_le_iff_le_comap.2 ?_) ?_
      · rintro _ ⟨y, rfl⟩
        exact ⟨_, (key y).symm⟩
      · rintro _ ⟨z, rfl⟩
        obtain ⟨y, rfl⟩ := (S.kernelDualEquiv hF).surjective z
        exact ⟨_, ⟨y, rfl⟩, key y⟩
    · obtain ⟨e⟩ := ih hL
      refine S.exists_kernel_dualExt_equiv_succ (p := s + (q + 1)) hπ (by omega) (by omega)
        (e.trans (c (q + 1)).symm) ?_
      have := S.subsingleton_dualExt_pi m (show s + (q + 1) ≠ s by omega)
      have := S.subsingleton_dualExt_kernel_pi m q
      rw [LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by
          rw [show x = 0 from Subtype.ext (Subsingleton.elim _ _), map_zero, map_zero]),
        LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by
          rw [Subsingleton.elim x 0, map_zero, map_zero]),
        Submodule.map_bot]

omit [IsNoetherianRing R] [Algebra ℚ R] in
/-- The extension of a map of kernels is that map on the kernel. -/
theorem extendHom_coe [Module ℚ M] {M' : Type u} [AddCommGroup M'] [Module D M']
    (h : S.IsTorsion M) (g : S.kernel M →ₗ[D₀] S.kernel M') (v : S.kernel M) :
    extendHom h g (v : M) = (g v : M') :=
  congrArg Subtype.val (LinearMap.congr_fun ((homEquiv h).apply_symm_apply g) v)

omit [IsNoetherianRing R] in
/-- Supported modules with isomorphic kernels are isomorphic. -/
theorem nonempty_equiv_of_kernel_equiv {M' : Type u} [AddCommGroup M'] [Module D M']
    (h : S.IsTorsion M) (h' : S.IsTorsion M') (e : S.kernel M ≃ₗ[D₀] S.kernel M') :
    Nonempty (M ≃ₗ[D] M') := by
  let _ := S.ratModule M
  let _ := S.ratModule M'
  refine ⟨LinearEquiv.ofLinearMap (extendHom h e.toLinearMap) (extendHom h' e.symm.toLinearMap)
    ((homEquiv h').injective (LinearMap.ext fun u => Subtype.ext ?_))
    ((homEquiv h).injective (LinearMap.ext fun u => Subtype.ext ?_))⟩
  · show extendHom h e.toLinearMap (extendHom h' e.symm.toLinearMap (u : M')) = (u : M')
    rw [extendHom_coe, extendHom_coe, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.apply_symm_apply]
  · show extendHom h' e.symm.toLinearMap (extendHom h e.toLinearMap (u : M)) = (u : M)
    rw [extendHom_coe, extendHom_coe, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e.symm_apply_apply]

variable {N : Type u} [AddCommGroup N] [Module D₀ N] [Module R N]

omit [IsNoetherianRing R] in
/-- The pushforward of a finite module is finite. -/
theorem finite_pushforward [Module.Finite D₀ N]
    (hR : ∀ (f : R) (x : N), f • x = Φ₀.coeff (S.proj f) • x) :
    Module.Finite D (S.Pushforward N) := by
  let _ := S.ratModule (S.Pushforward N)
  exact (finite_iff (S.isTorsion_pushforward hR)).2 (Module.Finite.equiv (S.unitEquiv hR))

/-- **Duality commutes with the pushforward along a slice.** -/
theorem exists_dualExt_pushforward_equiv [Module.Finite D₀ N]
    (hR : ∀ (f : R) (x : N), f • x = Φ₀.coeff (S.proj f) • x) {p q : ℕ} (hpq : s + q = p)
    [Module R (DualExt.{u} (ModuleCat.of D₀ N) q)]
    (hR' : ∀ (f : R) (x : DualExt.{u} (ModuleCat.of D₀ N) q),
      f • x = Φ₀.transpose.coeff (S.proj f) • x) :
    Nonempty (DualExt.{u} (ModuleCat.of D (S.Pushforward N)) p ≃ₗ[Dᵐᵒᵖ]
      S.transpose.Pushforward (DualExt.{u} (ModuleCat.of D₀ N) q)) := by
  subst hpq
  have := S.finite_pushforward hR
  let _ := S.ratModule (S.Pushforward N)
  let _ := S.transpose.ratModule (S.transpose.Pushforward (DualExt.{u} (ModuleCat.of D₀ N) q))
  have h := S.isTorsion_pushforward hR
  obtain ⟨e⟩ := S.exists_kernel_dualExt_equiv q h
  exact S.transpose.nonempty_equiv_of_kernel_equiv (S.isTorsion_dualExt _ h)
    (S.transpose.isTorsion_pushforward hR')
    ((e.trans (dualExtCongr.{u} (S.unitEquiv hR).toModuleIso q)).trans
      (S.transpose.unitEquiv hR'))

end DifferentialFrame.Slice

end
