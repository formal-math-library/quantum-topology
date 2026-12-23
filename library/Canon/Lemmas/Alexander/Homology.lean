import Canon.Lemmas.Alexander.Module
import Canon.Lemmas.GroupHomology.LowDegree
import Canon.Lemmas.TwistedAlexander.Laurent

/-!
# The Alexander module as first homology with Laurent polynomial coefficients

Let `φ` be a homomorphism from a group `G` onto the infinite cyclic group and let `A` be a
representation of `G` on a free module of rank one over `ℤ[T;T⁻¹]` on which `g` acts as
multiplication by `T ^ φ(g)`. The kernel of `φ` acts trivially on `A`, so the chain at an element
`k` of the kernel with coefficient a basis vector `e` is a cycle, and `k ↦ [e · k]` is a
homomorphism from the kernel to `H₁(G; A)`. It induces an additive isomorphism from the Alexander
module of `(G, φ)`, the abelianised kernel, onto `H₁(G; A)`
(`Alexander.moduleAddEquivH1`); this is Shapiro's lemma for the kernel of `φ`, in degree one.

With the conventions in force (`T` acts on the abelianised kernel as conjugation `k ↦ g k g⁻¹` by
an element with `φ g = 1`, and group homology is the homology of the standard complex of Mathlib)
the isomorphism is semilinear with respect to the involution `T ↦ T⁻¹`: conjugation by `g`
corresponds to multiplication by `T ^ (-φ(g))`. Hence the orders of `H₁(G; A)` are the images
under `T ↦ T⁻¹` of the orders of the Alexander module (`Alexander.isOrder_H1_iff`).
-/

namespace Alexander

open LaurentPolynomial groupHomology Finsupp

variable {G : Type} [Group G] (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
  (A : Rep ℤ[T;T⁻¹] G)

/-- If the group acts on `A` through `φ` by powers of `T`, the kernel of `φ` acts trivially. -/
theorem ρ_apply_of_mem_ker
    (hA : ∀ (g : G) (a : A), A.ρ g a = (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) • a)
    {k : G} (hk : k ∈ φ.ker) (a : A) : A.ρ k a = a := by
  rw [hA, MonoidHom.mem_ker.mp hk, toAdd_one, T_zero, one_smul]

/-- A chain at a conjugate `g k g⁻¹` of an element `k` that acts trivially is homologous to the
chain at `k` with coefficient moved by `g⁻¹`. -/
theorem single_conj_sub_mem_boundaries₁ (g k : G) (hk : ∀ a : A, A.ρ k a = a) (a : A) :
    single (g * k * g⁻¹) a - single k (A.ρ g⁻¹ a) ∈ boundaries₁ A := by
  have hk' : ∀ a : A, A.ρ k⁻¹ a = a := by
    intro a
    have h := hk (A.ρ k⁻¹ a)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h
    exact h.symm
  have r1 := single_mul_sub_mem_boundaries₁ A g (k * g⁻¹) a
  have r2 := single_mul_sub_mem_boundaries₁ A k g⁻¹ (A.ρ g⁻¹ a)
  have r3 := single_inv_add_mem_boundaries₁ A g (A.ρ g⁻¹ a)
  rw [hk'] at r2
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at r3
  have h := (boundaries₁ A).add_mem ((boundaries₁ A).add_mem r1 r2) r3
  have e : single (g * (k * g⁻¹)) a - (single g a + single (k * g⁻¹) (A.ρ g⁻¹ a))
        + (single (k * g⁻¹) (A.ρ g⁻¹ a) - (single k (A.ρ g⁻¹ a) + single g⁻¹ (A.ρ g⁻¹ a)))
        + (single g⁻¹ (A.ρ g⁻¹ a) + single g a)
      = single (g * k * g⁻¹) a - single k (A.ρ g⁻¹ a) := by
    rw [mul_assoc]
    abel
  rwa [e] at h

variable (hA : ∀ (g : G) (a : A), A.ρ g a = (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) • a)

/-- The homomorphism from the kernel of `φ` to `H₁(G; A)` that sends `k` to the class of the
chain at `k` with coefficient `e`. -/
noncomputable def kerToH1 (e : A) : φ.ker →* Multiplicative (H1 A) where
  toFun k := Multiplicative.ofAdd
    (H1OfFixed A (k : G) (fun a => ρ_apply_of_mem_ker φ A hA k.2 a) e)
  map_one' := by
    rw [← ofAdd_zero]
    congr 1
    exact (H1OfFixed_eq_zero_iff A _ _ e).mpr (single_one_mem_boundaries₁ (A := A) e)
  map_mul' k l := by
    rw [← ofAdd_add]
    congr 1
    have h := single_mul_sub_mem_boundaries₁ A (k : G) (l : G) e
    have hk' : A.ρ (k : G)⁻¹ e = e := ρ_apply_of_mem_ker φ A hA (inv_mem k.2) e
    rw [hk'] at h
    have hc : ∀ m : φ.ker, single (m : G) e ∈ cycles₁ A := fun m =>
      (single_mem_cycles₁_iff (m : G) e).mpr (ρ_apply_of_mem_ker φ A hA m.2 e)
    change H1π A ⟨single ((k * l : φ.ker) : G) e, hc (k * l)⟩
      = H1π A ⟨single (k : G) e, hc k⟩ + H1π A ⟨single (l : G) e, hc l⟩
    rw [← map_add]
    exact (H1π_eq_iff _ _).mpr h

/-- The additive map from the Alexander module of `(G, φ)` to `H₁(G; A)` that sends the class of
`k` to the class of the chain at `k` with coefficient `e`. -/
noncomputable def moduleToH1 (e : A) : Alexander.Module φ hφ →+ H1 A :=
  Module.lift φ hφ (kerToH1 φ A hA e)

theorem moduleToH1_mk (e : A) (k : φ.ker) :
    moduleToH1 φ hφ A hA e (Module.mk φ hφ k)
      = H1OfFixed A (k : G) (fun a => ρ_apply_of_mem_ker φ A hA k.2 a) e :=
  rfl

/-- The map `moduleToH1` is semilinear with respect to the involution `T ↦ T⁻¹`. -/
theorem moduleToH1_smul (e : A) (p : ℤ[T;T⁻¹]) (x : Alexander.Module φ hφ) :
    moduleToH1 φ hφ A hA e (p • x) = invert p • moduleToH1 φ hφ A hA e x := by
  refine Module.map_smul_of_T φ hφ (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingEquiv.toRingHom
    (moduleToH1 φ hφ A hA e) (fun n k => ?_) p x
  obtain ⟨g, hg⟩ := hφ (Multiplicative.ofAdd n)
  have h1 := T_smul_mk φ hφ g k
  rw [hg, toAdd_ofAdd] at h1
  rw [h1, moduleToH1_mk, moduleToH1_mk]
  change _ = invert (T n) • _
  rw [invert_T, ← map_smul]
  refine (H1π_eq_iff _ _).mpr ?_
  have h2 := single_conj_sub_mem_boundaries₁ A g (k : G)
    (fun a => ρ_apply_of_mem_ker φ A hA k.2 a) e
  have h3 : A.ρ g⁻¹ e = (T (-n) : ℤ[T;T⁻¹]) • e := by
    rw [hA, map_inv, hg, toAdd_inv, toAdd_ofAdd]
  rw [h3] at h2
  exact h2

section Inverse

variable (g₀ : G) (hg₀ : φ g₀ = Multiplicative.ofAdd 1)

include hg₀ in
/-- The value of `φ` on a power of an element `g₀` with `φ g₀ = 1`. -/
theorem map_zpow_eq_ofAdd (m : ℤ) : φ (g₀ ^ m) = Multiplicative.ofAdd m := by
  rw [map_zpow, hg₀, ← ofAdd_zsmul, smul_eq_mul, mul_one]

/-- The element `g * g₀ ^ (-φ(g))` of the kernel of `φ`, for `g₀` with `φ g₀ = 1`. -/
def kerPart (g : G) : φ.ker :=
  ⟨g * g₀ ^ (-Multiplicative.toAdd (φ g)), by
    rw [MonoidHom.mem_ker, map_mul, map_zpow_eq_ofAdd φ g₀ hg₀, ofAdd_neg, ofAdd_toAdd,
      mul_inv_cancel]⟩

theorem coe_kerPart (g : G) :
    (kerPart φ g₀ hg₀ g : G) = g * g₀ ^ (-Multiplicative.toAdd (φ g)) :=
  rfl

/-- The kernel part of an element of the kernel is the element. -/
theorem kerPart_coe (k : φ.ker) : kerPart φ g₀ hg₀ (k : G) = k := by
  apply Subtype.ext
  rw [coe_kerPart, MonoidHom.mem_ker.mp k.2, toAdd_one, neg_zero, zpow_zero, mul_one]

/-- The kernel part of a product: the class of `kerPart (g * h)` is the class of `kerPart g`
plus `T ^ φ(g)` times the class of `kerPart h`. -/
theorem mk_kerPart_mul (g h : G) :
    Module.mk φ hφ (kerPart φ g₀ hg₀ (g * h))
      = Module.mk φ hφ (kerPart φ g₀ hg₀ g)
        + (T (Multiplicative.toAdd (φ g)) : ℤ[T;T⁻¹]) • Module.mk φ hφ (kerPart φ g₀ hg₀ h) := by
  have h1 := T_smul_mk φ hφ (g₀ ^ Multiplicative.toAdd (φ g)) (kerPart φ g₀ hg₀ h)
  rw [map_zpow_eq_ofAdd φ g₀ hg₀, toAdd_ofAdd] at h1
  rw [h1, ← Module.mk_mul]
  congr 1
  apply Subtype.ext
  change g * h * g₀ ^ (-Multiplicative.toAdd (φ (g * h)))
    = g * g₀ ^ (-Multiplicative.toAdd (φ g))
      * (g₀ ^ Multiplicative.toAdd (φ g) * (h * g₀ ^ (-Multiplicative.toAdd (φ h)))
        * (g₀ ^ Multiplicative.toAdd (φ g))⁻¹)
  rw [map_mul, toAdd_mul, neg_add, zpow_add, zpow_neg, zpow_neg]
  group

/-- The additive map from 1-chains to the Alexander module which sends the chain at `g` with
coefficient `a` to `ε(a)(T⁻¹)` times the class of `g * g₀ ^ (-φ(g))`. -/
noncomputable def chainToModule (ε : A →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) :
    (G →₀ A) →+ Alexander.Module φ hφ :=
  Finsupp.liftAddHom fun g =>
    { toFun := fun a => invert (ε a) • Module.mk φ hφ (kerPart φ g₀ hg₀ g)
      map_zero' := by rw [map_zero, map_zero, zero_smul]
      map_add' := fun a b => by rw [map_add, map_add, add_smul] }

theorem chainToModule_single (ε : A →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) (g : G) (a : A) :
    chainToModule φ hφ A g₀ hg₀ ε (single g a)
      = invert (ε a) • Module.mk φ hφ (kerPart φ g₀ hg₀ g) := by
  simp [chainToModule]

include hA in
/-- The map `chainToModule` vanishes on boundaries. -/
theorem chainToModule_eq_zero_of_mem_boundaries₁ (ε : A →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) {z : G →₀ A}
    (hz : z ∈ boundaries₁ A) : chainToModule φ hφ A g₀ hg₀ ε z = 0 := by
  obtain ⟨w, rfl⟩ := hz
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | single gh a =>
    obtain ⟨g, h⟩ := gh
    rw [d₂₁_single, map_add, map_sub, chainToModule_single, chainToModule_single,
      chainToModule_single, mk_kerPart_mul, hA, map_smul, smul_eq_mul, map_mul, map_inv,
      toAdd_inv, invert_T, neg_neg, smul_add, mul_smul, smul_comm (invert (ε a))]
    abel

end Inverse

include hA in
/-- The map `moduleToH1` is injective when `e` is a basis of `A`. -/
theorem moduleToH1_injective (ε : A ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) :
    Function.Injective (moduleToH1 φ hφ A hA (ε.symm 1)) := by
  obtain ⟨g₀, hg₀⟩ := hφ (Multiplicative.ofAdd 1)
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Module.induction_on with
  | h k =>
    rw [moduleToH1_mk, H1OfFixed_eq_zero_iff] at hx
    have h := chainToModule_eq_zero_of_mem_boundaries₁ φ hφ A hA g₀ hg₀ ε.toLinearMap hx
    rw [chainToModule_single, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_one,
      one_smul, kerPart_coe] at h
    exact h

section Surjective

/-- The inclusion of the 1-chains supported on the kernel of `φ`. -/
noncomputable def kerChain : (φ.ker →₀ A) →ₗ[ℤ[T;T⁻¹]] (G →₀ A) :=
  Finsupp.lmapDomain A ℤ[T;T⁻¹] (Subtype.val : φ.ker → G)

theorem kerChain_single (k : φ.ker) (a : A) : kerChain φ A (single k a) = single (k : G) a := by
  simp [kerChain, Finsupp.lmapDomain_apply]

include hA in
/-- Chains supported on the kernel of `φ` are cycles. -/
theorem kerChain_mem_cycles₁ (c : φ.ker →₀ A) : kerChain φ A c ∈ cycles₁ A := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | single k a =>
    rw [kerChain_single]
    exact (single_mem_cycles₁_iff _ _).mpr (ρ_apply_of_mem_ker φ A hA k.2 a)

/-- The class in `H₁(G; A)` of a chain supported on the kernel of `φ`. -/
noncomputable def kerChainClass : (φ.ker →₀ A) →ₗ[ℤ[T;T⁻¹]] H1 A :=
  (H1π A).hom ∘ₗ LinearMap.codRestrict (cycles₁ A) (kerChain φ A) (kerChain_mem_cycles₁ φ A hA)

/-- The classes of the chains supported on the kernel of `φ` are in the image of
`moduleToH1`. -/
theorem kerChainClass_mem_range (ε : A ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) (c : φ.ker →₀ A) :
    kerChainClass φ A hA c ∈ Set.range (moduleToH1 φ hφ A hA (ε.symm 1)) := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by rw [map_add, map_add, hx', hy']⟩
  | single k a =>
    refine ⟨invert (ε a) • Module.mk φ hφ k, ?_⟩
    have e1 : ε a • ε.symm 1 = a := by
      rw [← map_smul, smul_eq_mul, mul_one, ε.symm_apply_apply]
    rw [moduleToH1_smul, involutive_invert, moduleToH1_mk, ← map_smul, e1]
    refine (H1π_eq_iff _ _).mpr ?_
    change single (k : G) a - kerChain φ A (single k a) ∈ boundaries₁ A
    rw [kerChain_single, sub_self]
    exact zero_mem _

include hA in
/-- Every 1-chain is homologous to the sum of a chain supported on the kernel of `φ` and a chain
at `g₀`. -/
theorem exists_kerChain_sub_mem_boundaries₁ (g₀ : G) (hg₀ : φ g₀ = Multiplicative.ofAdd 1)
    (c : G →₀ A) :
    ∃ (c' : φ.ker →₀ A) (b : A), c - (kerChain φ A c' + single g₀ b) ∈ boundaries₁ A := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨x', bx, hx⟩ := hx
    obtain ⟨y', by', hy⟩ := hy
    refine ⟨x' + y', bx + by', ?_⟩
    have h := (boundaries₁ A).add_mem hx hy
    have e : x - (kerChain φ A x' + single g₀ bx) + (y - (kerChain φ A y' + single g₀ by'))
        = x + y - (kerChain φ A (x' + y') + single g₀ (bx + by')) := by
      rw [map_add, single_add]
      abel
    rwa [e] at h
  | single g a =>
    have h1 := single_mul_sub_mem_boundaries₁ A (kerPart φ g₀ hg₀ g : G)
      (g₀ ^ Multiplicative.toAdd (φ g)) a
    rw [ρ_apply_of_mem_ker φ A hA (inv_mem (kerPart φ g₀ hg₀ g).2)] at h1
    obtain ⟨b, hb⟩ := exists_single_zpow_sub_single_mem_boundaries₁ A g₀
      (Multiplicative.toAdd (φ g)) a
    refine ⟨single (kerPart φ g₀ hg₀ g) a, b, ?_⟩
    have h := (boundaries₁ A).add_mem h1 hb
    have e2 : (kerPart φ g₀ hg₀ g : G) * g₀ ^ Multiplicative.toAdd (φ g) = g := by
      rw [coe_kerPart, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    rw [e2] at h
    rw [kerChain_single]
    have e : single g a - (single (kerPart φ g₀ hg₀ g : G) a
          + single (g₀ ^ Multiplicative.toAdd (φ g)) a)
        + (single (g₀ ^ Multiplicative.toAdd (φ g)) a - single g₀ b)
        = single g a - (single (kerPart φ g₀ hg₀ g : G) a + single g₀ b) := by
      abel
    rwa [e] at h

/-- The map `moduleToH1` is surjective when `e` is a basis of `A`. -/
theorem moduleToH1_surjective (ε : A ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) :
    Function.Surjective (moduleToH1 φ hφ A hA (ε.symm 1)) := by
  obtain ⟨g₀, hg₀⟩ := hφ (Multiplicative.ofAdd 1)
  intro y
  induction y using H1_induction_on with
  | h z =>
    obtain ⟨c', b, hb⟩ := exists_kerChain_sub_mem_boundaries₁ φ A hA g₀ hg₀ z.1
    have hcyc : single g₀ b ∈ cycles₁ A := by
      have h2 := (cycles₁ A).sub_mem z.2 (boundaries₁_le_cycles₁ A hb)
      have h3 := (cycles₁ A).sub_mem h2 (kerChain_mem_cycles₁ φ A hA c')
      have e : (z : G →₀ A) - (z - (kerChain φ A c' + single g₀ b)) - kerChain φ A c'
          = single g₀ b := by
        abel
      rwa [e] at h3
    have hb0 : b = 0 := by
      have h4 := (single_mem_cycles₁_iff g₀ b).mp hcyc
      rw [hA, hg₀, toAdd_ofAdd] at h4
      have h5 : (T 1 - 1 : ℤ[T;T⁻¹]) * ε b = 0 := by
        rw [sub_mul, one_mul, ← smul_eq_mul, ← map_smul, h4, sub_self]
      have h6 := (mul_eq_zero.mp h5).resolve_left TwistedAlexanderB.T_one_sub_one_ne_zero
      exact ε.map_eq_zero_iff.mp h6
    obtain ⟨x, hx⟩ := kerChainClass_mem_range φ hφ A hA ε c'
    refine ⟨x, ?_⟩
    rw [hx]
    refine (H1π_eq_iff _ _).mpr ?_
    have h7 := (boundaries₁ A).neg_mem hb
    rw [hb0, single_zero, add_zero, neg_sub] at h7
    exact h7

end Surjective

/-- The additive isomorphism from the Alexander module of `(G, φ)` onto `H₁(G; A)`, for a
representation `A` of `G` on a free module of rank one over `ℤ[T;T⁻¹]` on which `G` acts through
`φ` by powers of `T`. -/
noncomputable def moduleAddEquivH1 (ε : A ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) :
    Alexander.Module φ hφ ≃+ H1 A :=
  AddEquiv.ofBijective (moduleToH1 φ hφ A hA (ε.symm 1))
    ⟨moduleToH1_injective φ hφ A hA ε, moduleToH1_surjective φ hφ A hA ε⟩

/-- The isomorphism `moduleAddEquivH1` is semilinear with respect to `T ↦ T⁻¹`. -/
theorem moduleAddEquivH1_smul (ε : A ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) (p : ℤ[T;T⁻¹])
    (x : Alexander.Module φ hφ) :
    moduleAddEquivH1 φ hφ A hA ε (p • x) = invert p • moduleAddEquivH1 φ hφ A hA ε x :=
  moduleToH1_smul φ hφ A hA (ε.symm 1) p x

include hA in
/-- The orders of `H₁(G; A)` are the images under `T ↦ T⁻¹` of the orders of the Alexander module
of `(G, φ)`. -/
theorem isOrder_H1_iff (ε : A ≃ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹]) (Δ : ℤ[T;T⁻¹]) :
    _root_.Module.IsOrderB ℤ[T;T⁻¹] (H1 A) Δ ↔
      _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) (invert Δ) := by
  have h := _root_.Module.isOrder_ringEquiv_iff
    (invert : ℤ[T;T⁻¹] ≃ₐ[ℤ] ℤ[T;T⁻¹]).toRingEquiv (moduleAddEquivH1 φ hφ A hA ε)
    (moduleAddEquivH1_smul φ hφ A hA ε) (d := invert Δ)
  change _root_.Module.IsOrderB ℤ[T;T⁻¹] (H1 A) (invert (invert Δ)) ↔ _ at h
  rwa [involutive_invert] at h

end Alexander
