import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Transpose
import Canon.Lemmas.ClassicalLanglands.SixOperations.RegularKoszulKashiwara
import Mathlib.RingTheory.Filtration

/-!
# The generator of the modules supported on a slice

For a slice of a frame with coordinates `y` the quotient `D ⧸ ∑ D yⱼ` is supported on the slice
and its kernel is free on the class of `1`, so every finite supported module is a quotient of a
finite sum of copies of it, and taking kernels is exact on supported modules. In a noetherian ring of
characteristic zero the coordinates form a regular sequence.

## Main results

* `DifferentialFrame.Slice.isRightRegular_coord`
* `DifferentialFrame.Slice.transpose`: the slice of the transposed frames.
* `DifferentialFrame.Slice.ofKernel`: elements of the kernel as maps out of `D ⧸ ∑ D yⱼ`.
* `DifferentialFrame.Slice.restrictHom_surjective`, `DifferentialFrame.Slice.restrictHom_exact`
* `DifferentialFrame.Slice.exists_surjective_ofKernel`
-/

noncomputable section

universe u

open ClassicalLanglands.SixOperations Function

namespace DifferentialFrame.Slice

variable {R D R₀ D₀ : Type u} [CommRing R] [Ring D] [CommRing R₀] [Ring D₀] {r s : ℕ}
  {Φ : DifferentialFrame R D (r + s)} {Φ₀ : DifferentialFrame R₀ D₀ r} (S : Φ.Slice Φ₀)

/-- The slice of the transposed frames. -/
def transpose : Φ.transpose.Slice Φ₀.transpose where
  proj := S.proj
  proj_surjective := S.proj_surjective
  coord := S.coord
  ker_proj := S.ker_proj
  der_coord := S.der_coord
  proj_der := S.proj_der

include S in
/-- The coordinates of a slice form a regular sequence. -/
theorem isRightRegular_coord [IsNoetherianRing R] [Algebra ℚ R] :
    RightQuotient.IsRightRegular S.coord := by
  intro i x hx
  set y := S.coord i
  set I := RightQuotient.leftIdeal S.coord i
  set d := Φ.der (Fin.natAdd r i)
  have hd : ∀ a ∈ I, d a ∈ I := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨l, hl, rfl⟩ := ha
      have hne : Fin.natAdd r i ≠ Fin.natAdd r l := fun h =>
        (ne_of_gt hl) (congrArg Fin.val (Fin.natAdd_injective _ _ h))
      simp only [d, S.der_coord, if_neg hne]
      exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a ha' ha =>
      rw [smul_eq_mul, Derivation.leibniz]
      exact add_mem (I.smul_mem c ha) (by
        rw [smul_eq_mul, mul_comm]
        exact I.smul_mem (d c) ha')
  have hy : d y = 1 := by simp only [d, y, S.der_coord, if_true]
  have key : ∀ m, d^[m + 1] x * y + (m + 1) • d^[m] x ∈ I := by
    intro m
    induction m with
    | zero =>
      have h := hd _ hx
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hy, mul_one, mul_comm y, add_comm] at h
      simpa using h
    | succ m ih =>
      have h := hd _ ih
      rw [map_add, map_nsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hy, mul_one,
        ← Function.iterate_succ_apply' d, ← Function.iterate_succ_apply' d] at h
      convert h using 1
      rw [succ_nsmul]
      ring
  have hpow : ∀ k m, d^[m] x ∈ I ⊔ Ideal.span {y} ^ k := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      have h1 : d^[m + 1] x * y ∈ I ⊔ Ideal.span {y} ^ (k + 1) := by
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (ih (m + 1))
        rw [← hab, add_mul]
        refine add_mem (Submodule.mem_sup_left (Ideal.mul_mem_right _ _ ha))
          (Submodule.mem_sup_right ?_)
        rw [pow_succ]
        exact Ideal.mul_mem_mul hb (Ideal.mem_span_singleton_self y)
      have h2 := sub_mem (Submodule.mem_sup_left (key m) :
        _ ∈ I ⊔ Ideal.span {y} ^ (k + 1)) h1
      rw [add_sub_cancel_left, nsmul_eq_mul] at h2
      have h3 := Ideal.mul_mem_left (I ⊔ Ideal.span {y} ^ (k + 1))
        (algebraMap ℚ R ((m + 1 : ℕ) : ℚ)⁻¹) h2
      rwa [← map_natCast (algebraMap ℚ R), ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero), map_one, one_mul] at h3
  let J : Ideal R := Ideal.span {y}
  have hmem : Submodule.Quotient.mk (p := I) x ∈
      (⨅ k : ℕ, J ^ k • ⊤ : Submodule R (R ⧸ I)) := by
    refine (Submodule.mem_iInf _).2 fun k => ?_
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hpow k 0)
    rw [Function.iterate_zero, id_eq] at hab
    have : Submodule.Quotient.mk (p := I) x = b • Submodule.Quotient.mk 1 := by
      rw [← hab, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero I).2 ha, zero_add,
        ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem_smul hb trivial
  obtain ⟨⟨a, ha⟩, hax⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff J _).1 hmem
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_eq_mul] at hax
  have h4 : c * y * x ∈ I := by
    rw [mul_assoc, mul_comm y]
    exact Ideal.mul_mem_left I c hx
  simpa using sub_mem h4 hax

variable (M : Type u) [AddCommGroup M] [Module D M] {M' : Type u} [AddCommGroup M'] [Module D M']
  {M'' : Type u} [AddCommGroup M''] [Module D M'']

theorem coe_quotientGenerator :
    (S.quotientGenerator : S.CoordQuotient) = Submodule.Quotient.mk 1 :=
  rfl

variable {M}

/-- An element of the kernel as a map out of the quotient by the coordinates. -/
def ofKernel (u : S.kernel M) : S.CoordQuotient →ₗ[D] M :=
  (RightQuotient.leftIdeal (fun j => Φ.coeff (S.coord j)) s).liftQ
    (LinearMap.toSpanSingleton D M (u : M)) <| Submodule.span_le.2 <| by
      rintro _ ⟨j, -, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact u.2 j

theorem ofKernel_mk (u : S.kernel M) (P : D) :
    S.ofKernel u (Submodule.Quotient.mk P) = P • (u : M) :=
  rfl

/-- A map out of the quotient by the coordinates is the element to which it takes `1`. -/
theorem hom_coordQuotient_ext {f g : S.CoordQuotient →ₗ[D] M}
    (h : f S.quotientGenerator = g S.quotientGenerator) : f = g :=
  Submodule.linearMap_qext _ (LinearMap.ext_ring h)

theorem ofKernel_quotientGenerator (u : S.kernel M) : S.ofKernel u S.quotientGenerator = u :=
  one_smul D (u : M)

/-- The map of an element of a kernel followed by a map is that of the image. -/
theorem comp_ofKernel (f : M →ₗ[D] M') (u : S.kernel M) :
    f ∘ₗ S.ofKernel u = S.ofKernel (S.restrictHom f u) :=
  S.hom_coordQuotient_ext (by rw [LinearMap.comp_apply, ofKernel_quotientGenerator, ofKernel_quotientGenerator,
    coe_restrictHom])

theorem ofKernel_add (u v : S.kernel M) : S.ofKernel (u + v) = S.ofKernel u + S.ofKernel v :=
  S.hom_coordQuotient_ext (by rw [LinearMap.add_apply, ofKernel_quotientGenerator, ofKernel_quotientGenerator,
    ofKernel_quotientGenerator, AddSubgroup.coe_add])

/-- Multiples of an element of the kernel come from endomorphisms of the quotient. -/
theorem ofKernel_smul (a : D₀) (u : S.kernel M) :
    S.ofKernel (a • u) = S.ofKernel u ∘ₗ S.ofKernel (a • S.quotientGenerator) := by
  rw [comp_ofKernel]
  congr 1
  rw [map_smul]
  exact congrArg (a • ·) (Subtype.ext (S.ofKernel_quotientGenerator u).symm)

variable (M) in
/-- Modules carry one structure over `ℚ` compatible with the operators. -/
abbrev ratModule (_S : Φ.Slice Φ₀) [Algebra ℚ R] : Module ℚ M :=
  Module.compHom M (Φ.coeff.comp (algebraMap ℚ R))

theorem isTorsion_of_injective {f : M →ₗ[D] M'} (hf : Injective f) (h : S.IsTorsion M') :
    S.IsTorsion M := fun m j => by
  obtain ⟨p, hp⟩ := h (f m) j
  exact ⟨p, hf (by rw [map_smul, hp, map_zero])⟩

theorem isTorsion_of_surjective {f : M →ₗ[D] M'} (hf : Surjective f) (h : S.IsTorsion M) :
    S.IsTorsion M' := fun m j => by
  obtain ⟨m, rfl⟩ := hf m
  obtain ⟨p, hp⟩ := h m j
  exact ⟨p, by rw [← map_smul, hp, map_zero]⟩

theorem isTorsion_pi {ι : Type*} [Fintype ι] {W : ι → Type u} [∀ k, AddCommGroup (W k)]
    [∀ k, Module D (W k)] (h : ∀ k, S.IsTorsion (W k)) : S.IsTorsion (∀ k, W k) := fun m j => by
  choose p hp using fun k => h k (m k) j
  refine ⟨Finset.univ.sup p, funext fun k => ?_⟩
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := p) (Finset.mem_univ k))
  rw [Pi.smul_apply, he, add_comm (p k), pow_add, map_mul, mul_smul, hp, smul_zero]
  rfl

theorem restrictHom_injective {f : M →ₗ[D] M'} (hf : Injective f) :
    Injective (S.restrictHom f) :=
  fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))

variable [Algebra ℚ R]

/-- Taking kernels keeps surjections out of supported modules. -/
theorem restrictHom_surjective (h : S.IsTorsion M) {f : M →ₗ[D] M'} (hf : Surjective f) :
    Surjective (S.restrictHom f) := by
  classical
  let _ := S.ratModule M
  let _ := S.ratModule M'
  have h' := S.isTorsion_of_surjective hf h
  have htop : expand h' (LinearMap.range (S.restrictHom f)) = ⊤ := by
    rw [eq_top_iff]
    intro m' _
    obtain ⟨m, rfl⟩ := hf m'
    rw [← sum_components h m, ← Finsupp.sum_single (S.components h m), Finsupp.sum, map_sum,
      map_sum]
    refine sum_mem fun a _ => ?_
    rw [sum_single, map_smul]
    refine Submodule.smul_mem _ _ fun b => ?_
    rw [← coe_restrictHom S f, components_coe, Finsupp.single_apply]
    split_ifs
    exacts [⟨_, rfl⟩, zero_mem _]
  rw [← LinearMap.range_eq_top, ← restrict_expand h' (LinearMap.range (S.restrictHom f)), htop]
  exact Submodule.eq_top_iff'.2 fun _ => trivial

/-- Taking kernels is exact on supported modules. -/
theorem restrictHom_exact (h : S.IsTorsion M) {f : M →ₗ[D] M'} {g : M' →ₗ[D] M''}
    (hfg : Exact f g) : Exact (S.restrictHom f) (S.restrictHom g) := fun u => by
  refine ⟨fun hu => ?_, ?_⟩
  · let v : S.kernel (LinearMap.range f) := ⟨⟨(u : M'), (hfg _).1 (congrArg Subtype.val hu)⟩,
      fun j => Subtype.ext (u.2 j)⟩
    obtain ⟨w, hw⟩ := S.restrictHom_surjective h f.surjective_rangeRestrict v
    exact ⟨w, Subtype.ext (congrArg (fun z => (z.1.1 : M')) hw)⟩
  · rintro ⟨w, rfl⟩
    exact Subtype.ext (hfg.apply_apply_eq_zero (w : M))

/-- The kernel of the quotient by the coordinates is free on the class of `1`. -/
theorem bijective_smul_quotientGenerator :
    Bijective (LinearMap.toSpanSingleton D₀ (S.kernel S.CoordQuotient) S.quotientGenerator) :=
  letI := S.ratModule S.CoordQuotient
  S.quotientKernelEquiv.bijective

/-- The standard elements of the kernel of a sum of copies of the quotient. -/
def coordBasis {m : ℕ} (k : Fin m) : S.kernel (Fin m → S.CoordQuotient) :=
  S.restrictHom (LinearMap.single D (fun _ => S.CoordQuotient) k) S.quotientGenerator

theorem span_range_coordBasis (m : ℕ) :
    Submodule.span D₀ (Set.range (S.coordBasis (m := m))) = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hu : u = ∑ k, (S.restrictHom (LinearMap.single D (fun _ => S.CoordQuotient) k))
      (S.restrictHom (LinearMap.proj k) u) := by
    refine Subtype.ext ?_
    rw [AddSubgroup.val_finsetSum]
    exact (Finset.univ_sum_single (u : Fin m → S.CoordQuotient)).symm
  rw [hu]
  refine sum_mem fun k _ => ?_
  obtain ⟨a, ha⟩ := S.bijective_smul_quotientGenerator.2 (S.restrictHom (LinearMap.proj k) u)
  rw [← ha, LinearMap.toSpanSingleton_apply, map_smul]
  exact Submodule.smul_mem _ a (Submodule.subset_span ⟨k, rfl⟩)

/-- A finite supported module is a quotient of a sum of copies of the quotient by the
coordinates. -/
theorem exists_surjective_ofKernel (h : S.IsTorsion M) [Module.Finite D M] :
    ∃ (m : ℕ) (π : (Fin m → S.CoordQuotient) →ₗ[D] M), Surjective π := by
  classical
  let _ := S.ratModule M
  have : Module.Finite D₀ (S.kernel M) := (finite_iff h).1 inferInstance
  obtain ⟨m, u, hu⟩ := Module.Finite.exists_fin (R := D₀) (M := S.kernel M)
  let π : (Fin m → S.CoordQuotient) →ₗ[D] M := ∑ k, S.ofKernel (u k) ∘ₗ LinearMap.proj k
  refine ⟨m, π, LinearMap.range_eq_top.1 ?_⟩
  rw [← expand_restrict h (LinearMap.range π)]
  have hres : S.restrict (LinearMap.range π) = ⊤ := by
    rw [← top_le_iff, ← hu, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine mem_restrict.2 ⟨Pi.single k S.quotientGenerator, ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single k]
    · rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, ofKernel_quotientGenerator]
    · intro l _ hl
      rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne hl, map_zero]
    · simp
  rw [hres]
  exact Submodule.eq_top_iff'.2 fun _ _ => trivial

end DifferentialFrame.Slice

end
