import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.DualityCoordinate
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.GoodFiltration

/-!
# Duals of supported modules in the codimension

For a finite module supported on a slice of codimension `s` the extensions by the operators
vanish below degree `s`, are supported on the transposed slice in every degree, and in degree `s`
their kernel is the dual of the kernel.

## Main results

* `DifferentialFrame.Slice.subsingleton_dualExt_of_lt`
* `DifferentialFrame.Slice.isTorsion_dualExt`
* `DifferentialFrame.Slice.dualPairing_bijective`
-/

noncomputable section

universe u

open CategoryTheory Abelian FilteredAlgebra ClassicalLanglands.SixOperations Function

namespace DifferentialFrame.Slice

variable {R D R₀ D₀ : Type u} [CommRing R] [Ring D] [CommRing R₀] [Ring D₀] {r s : ℕ}
  {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r} (S : Φ.Slice Φ₀)
  {L M N : Type u} [AddCommGroup L] [Module D L] [AddCommGroup M] [Module D M] [AddCommGroup N]
  [Module D N]

/-- A map of modules on the kernels of the extensions by the operators. -/
def dualKernelMap (f : L →ₗ[D] M) (q : ℕ) :
    S.transpose.kernel (DualExt.{u} (ModuleCat.of D M) q) →ₗ[D₀ᵐᵒᵖ]
      S.transpose.kernel (DualExt.{u} (ModuleCat.of D L) q) :=
  S.transpose.restrictHom (dualExtMap (ModuleCat.ofHom f) q)

theorem coe_dualKernelMap (f : L →ₗ[D] M) (q : ℕ)
    (x : S.transpose.kernel (DualExt.{u} (ModuleCat.of D M) q)) :
    (S.dualKernelMap f q x : DualExt.{u} (ModuleCat.of D L) q) =
      dualExtMap (ModuleCat.ofHom f) q x :=
  rfl

theorem dualKernelMap_comp (f : L →ₗ[D] M) (g : M →ₗ[D] N) {q : ℕ}
    (x : S.transpose.kernel (DualExt.{u} (ModuleCat.of D N) q)) :
    S.dualKernelMap (g ∘ₗ f) q x = S.dualKernelMap f q (S.dualKernelMap g q x) :=
  Subtype.ext (dualExtMap_comp (ModuleCat.ofHom f) (ModuleCat.ofHom g) x.1)

theorem dualKernelMap_add (f g : L →ₗ[D] M) {q : ℕ}
    (x : S.transpose.kernel (DualExt.{u} (ModuleCat.of D M) q)) :
    S.dualKernelMap (f + g) q x = S.dualKernelMap f q x + S.dualKernelMap g q x :=
  Subtype.ext (dualExtMap_add (ModuleCat.ofHom f) (ModuleCat.ofHom g) x.1)

/-- A surjection and its kernel. -/
abbrev kerSequence (π : M →ₗ[D] N) : ShortComplex (ModuleCat.{u} D) :=
  ShortComplex.mk (ModuleCat.ofHom (LinearMap.ker π).subtype) (ModuleCat.ofHom π)
    (ModuleCat.hom_ext (LinearMap.ext fun x => x.2))

omit S in
theorem shortExact_kerSequence {π : M →ₗ[D] N} (hπ : Surjective π) :
    (kerSequence π).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by
    rintro ⟨y, rfl⟩
    exact y.2⟩) Subtype.val_injective hπ

theorem finite_ker_pi [IsNoetherianRing R] {m : ℕ}
    (π : (Fin m → S.CoordQuotient) →ₗ[D] M) : Module.Finite D (LinearMap.ker π) := by
  have := Φ.isNoetherian_of_finite (Fin m → S.CoordQuotient)
  infer_instance

variable [IsNoetherianRing R] [Algebra ℚ R]

theorem subsingleton_dualExt_pi (m : ℕ) {q : ℕ} (hq : q ≠ s) :
    Subsingleton (DualExt.{u} (ModuleCat.of D (Fin m → S.CoordQuotient)) q) :=
  have := S.subsingleton_dualExt_coordQuotient hq
  subsingleton_of_forall_eq 0 fun x =>
    dualExtMap_pi_eq_zero x fun _ => Subsingleton.elim _ _

theorem isTorsion_dualExt_pi (m : ℕ) :
    S.transpose.IsTorsion (DualExt.{u} (ModuleCat.of D (Fin m → S.CoordQuotient)) s) :=
  S.transpose.isTorsion_of_injective
    (f := LinearMap.pi fun k => dualExtMap
      (ModuleCat.ofHom (LinearMap.single D (fun _ : Fin m => S.CoordQuotient) k)) s)
    ((injective_iff_map_eq_zero _).2 fun x hx => dualExtMap_pi_eq_zero x fun k => congrFun hx k)
    (S.transpose.isTorsion_pi fun _ => S.isTorsion_dualExt_coordQuotient)

include S in
/-- **Vanishing below the codimension.** -/
theorem subsingleton_dualExt_of_lt : ∀ (q : ℕ) {M : Type u} [AddCommGroup M] [Module D M]
    [Module.Finite D M], S.IsTorsion M → q < s →
      Subsingleton (DualExt.{u} (ModuleCat.of D M) q)
  | 0, M, _, _, _, h, hq => by
    obtain ⟨m, π, hπ⟩ := S.exists_surjective_ofKernel h
    have := (shortExact_kerSequence hπ).epi_g
    have := S.subsingleton_dualExt_pi m hq.ne
    exact (dualExtMap_injective_zero (f := (kerSequence π).g)).subsingleton
  | q + 1, M, _, _, _, h, hq => by
    obtain ⟨m, π, hπ⟩ := S.exists_surjective_ofKernel h
    have := S.finite_ker_pi π
    have := subsingleton_dualExt_of_lt q
      (S.isTorsion_of_injective (f := (LinearMap.ker π).subtype) Subtype.val_injective
        (S.isTorsion_pi fun _ => S.isTorsion_quotient)) (Nat.lt_of_succ_lt hq)
    exact (dualExtDelta_surjective (shortExact_kerSequence hπ) (add_comm 1 q)
      (S.subsingleton_dualExt_pi m hq.ne)).subsingleton

omit [IsNoetherianRing R] [Algebra ℚ R] in
theorem isTorsion_ker_pi {m : ℕ} (π : (Fin m → S.CoordQuotient) →ₗ[D] M) :
    S.IsTorsion (LinearMap.ker π) :=
  S.isTorsion_of_injective (f := (LinearMap.ker π).subtype) Subtype.val_injective
    (S.isTorsion_pi fun _ => S.isTorsion_quotient)

/-- A surjection from a sum of copies of the quotient is injective on extensions in the
codimension. -/
theorem dualExtMap_injective_codim {m : ℕ} {π : (Fin m → S.CoordQuotient) →ₗ[D] M}
    (hπ : Surjective π) : Injective (dualExtMap.{u} (ModuleCat.ofHom π) s) := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · have := (shortExact_kerSequence hπ).epi_g
    exact hs ▸ dualExtMap_injective_zero (f := (kerSequence π).g)
  · have := S.finite_ker_pi π
    have := S.subsingleton_dualExt_of_lt (s - 1) (S.isTorsion_ker_pi π) (Nat.sub_lt hs one_pos)
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (dualExtDelta_map_exact (shortExact_kerSequence hπ)
      (show 1 + (s - 1) = s by omega) x).1 hx
    rw [Subsingleton.elim y 0, map_zero]

/-- **The duals of supported modules are supported.** -/
theorem isTorsion_dualExt : ∀ (q : ℕ) {M : Type u} [AddCommGroup M] [Module D M]
    [Module.Finite D M], S.IsTorsion M →
      S.transpose.IsTorsion (DualExt.{u} (ModuleCat.of D M) q) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro M _ _ _ h
    obtain ⟨m, π, hπ⟩ := S.exists_surjective_ofKernel h
    rcases lt_trichotomy q s with hq | rfl | hq
    · have := S.subsingleton_dualExt_of_lt q h hq
      exact fun x j => ⟨0, by rw [Subsingleton.elim x 0, smul_zero]⟩
    · exact S.transpose.isTorsion_of_injective (S.dualExtMap_injective_codim hπ)
        (S.isTorsion_dualExt_pi m)
    · have := S.finite_ker_pi π
      exact S.transpose.isTorsion_of_surjective
        (dualExtDelta_surjective (shortExact_kerSequence hπ) (show 1 + (q - 1) = q by omega)
          (S.subsingleton_dualExt_pi m hq.ne'))
        (ih (q - 1) (by omega) (S.isTorsion_ker_pi π))

variable (M) in
/-- The kernel of the extensions in the codimension paired with the kernel of the module. -/
def dualPairing : S.transpose.kernel (DualExt.{u} (ModuleCat.of D M) s) →ₗ[D₀ᵐᵒᵖ]
    (S.kernel M →ₗ[D₀] D₀) where
  toFun x :=
    { toFun := fun u => S.topCoordinate (S.dualKernelMap (S.ofKernel u) s x)
      map_add' := fun u v => by rw [ofKernel_add, dualKernelMap_add, map_add]
      map_smul' := fun a u => by
        rw [ofKernel_smul, dualKernelMap_comp]
        generalize S.dualKernelMap (S.ofKernel u) s x = z
        conv_lhs => rw [← S.op_topCoordinate_smul z, map_smul,
          show S.dualKernelMap (S.ofKernel (a • S.quotientGenerator)) s S.coordTop =
            MulOpposite.op a • S.coordTop from S.dualExtMap_ofKernel_coordTop a,
          ← mul_smul, ← MulOpposite.op_mul, topCoordinate_smul_coordTop]
        rfl }
  map_add' x y := LinearMap.ext fun u => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
  map_smul' a x := LinearMap.ext fun u => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, RingHom.id_apply]

theorem dualPairing_apply (x : S.transpose.kernel (DualExt.{u} (ModuleCat.of D M) s))
    (u : S.kernel M) :
    S.dualPairing M x u = S.topCoordinate (S.dualKernelMap (S.ofKernel u) s x) :=
  rfl

/-- The pairing is natural. -/
theorem dualPairing_dualKernelMap (f : L →ₗ[D] M)
    (x : S.transpose.kernel (DualExt.{u} (ModuleCat.of D M) s)) :
    S.dualPairing L (S.dualKernelMap f s x) = S.dualPairing M x ∘ₗ S.restrictHom f :=
  LinearMap.ext fun u => by
    rw [LinearMap.comp_apply, dualPairing_apply, dualPairing_apply, ← comp_ofKernel,
      dualKernelMap_comp]

omit [IsNoetherianRing R] [Algebra ℚ R] in
theorem ofKernel_coordBasis {m : ℕ} (k : Fin m) :
    S.ofKernel (S.coordBasis k) = LinearMap.single D (fun _ : Fin m => S.CoordQuotient) k :=
  S.hom_coordQuotient_ext (by rw [ofKernel_quotientGenerator]; rfl)

theorem dualPairing_pi_bijective (m : ℕ) :
    Bijective (S.dualPairing (Fin m → S.CoordQuotient)) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_, fun φ => ?_⟩
  · refine dualExtMap_pi_eq_zero x.1 fun k => ?_
    have h := LinearMap.congr_fun hx (S.coordBasis k)
    rw [dualPairing_apply, LinearMap.zero_apply, EmbeddingLike.map_eq_zero_iff,
      ofKernel_coordBasis] at h
    exact congrArg Subtype.val h
  · refine ⟨∑ k, S.dualKernelMap (LinearMap.proj k) s
      (MulOpposite.op (φ (S.coordBasis k)) • S.coordTop),
      LinearMap.ext_on_range (S.span_range_coordBasis m) fun l => ?_⟩
    rw [dualPairing_apply, ofKernel_coordBasis, map_sum, map_sum, Finset.sum_eq_single l]
    · rw [← dualKernelMap_comp, show LinearMap.proj l ∘ₗ
          LinearMap.single D (fun _ : Fin m => S.CoordQuotient) l = LinearMap.id from
        LinearMap.ext fun x => Pi.single_eq_same (M := fun _ => S.CoordQuotient) l x,
        show S.dualKernelMap LinearMap.id s (MulOpposite.op (φ (S.coordBasis l)) • S.coordTop) =
          MulOpposite.op (φ (S.coordBasis l)) • S.coordTop from Subtype.ext (dualExtMap_id _),
        topCoordinate_smul_coordTop]
    · intro k _ hk
      rw [← dualKernelMap_comp, show LinearMap.proj k ∘ₗ
          LinearMap.single D (fun _ : Fin m => S.CoordQuotient) l = 0 from
        LinearMap.ext fun x => Pi.single_eq_of_ne (M := fun _ => S.CoordQuotient) hk x,
        show S.dualKernelMap (0 : S.CoordQuotient →ₗ[D] S.CoordQuotient) s _ = 0 from
          Subtype.ext (dualExtMap_zero _), map_zero]
    · simp

theorem dualPairing_injective [Module.Finite D M] (h : S.IsTorsion M) :
    Injective (S.dualPairing M) := by
  obtain ⟨m, π, hπ⟩ := S.exists_surjective_ofKernel h
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : S.dualKernelMap π s x = 0 := (S.dualPairing_pi_bijective m).1 <| by
    rw [dualPairing_dualKernelMap, hx, LinearMap.zero_comp, map_zero]
  exact Subtype.ext (S.dualExtMap_injective_codim hπ
    ((congrArg Subtype.val hx').trans (map_zero _).symm))

/-- **Duality in the codimension.** The kernel of the extensions in degree `s` is the dual of the
kernel. -/
theorem dualPairing_bijective [Module.Finite D M] (h : S.IsTorsion M) :
    Bijective (S.dualPairing M) := by
  refine ⟨S.dualPairing_injective h, fun φ => ?_⟩
  obtain ⟨m, π, hπ⟩ := S.exists_surjective_ofKernel h
  obtain ⟨y, hy⟩ := (S.dualPairing_pi_bijective m).2 (φ ∘ₗ S.restrictHom π)
  have := S.finite_ker_pi π
  have hy' : S.dualKernelMap (LinearMap.ker π).subtype s y = 0 :=
    S.dualPairing_injective (S.isTorsion_ker_pi π) <| by
      rw [dualPairing_dualKernelMap, hy, map_zero, LinearMap.comp_assoc]
      refine LinearMap.ext fun u => ?_
      rw [LinearMap.comp_apply, show (S.restrictHom π ∘ₗ S.restrictHom (LinearMap.ker π).subtype) u
        = 0 from Subtype.ext (u.1.2), map_zero]
      rfl
  obtain ⟨x, hx⟩ := (dualExtMap_exact (shortExact_kerSequence hπ) s y.1).1
    (congrArg Subtype.val hy')
  have hmem : x ∈ S.transpose.kernel (DualExt.{u} (ModuleCat.of D M) s) := fun j =>
    S.dualExtMap_injective_codim hπ (by rw [map_smul, map_zero]; exact hx ▸ y.2 j)
  refine ⟨⟨x, hmem⟩, LinearMap.ext fun u => ?_⟩
  obtain ⟨v, rfl⟩ :=
    S.restrictHom_surjective (S.isTorsion_pi fun _ => S.isTorsion_quotient) hπ u
  rw [← LinearMap.comp_apply, ← dualPairing_dualKernelMap,
    show S.dualKernelMap π s ⟨x, hmem⟩ = y from Subtype.ext hx, hy]
  rfl

end DifferentialFrame.Slice

end
