import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Extension
import Mathlib.Topology.Sets.Closeds

/-!
# Comparing coherent modules that agree at a generic point

In an induction on closed supports a property that passes between the terms of short exact
sequences is shared by two coherent modules as soon as their sections over one affine open around
a point are related by a linear map that is bijective after localisation at that point.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.IsExactClass`: the closure properties of the property.
* `AlgebraicGeometry.Scheme.Modules.IsExactClass.iff_of_linearMap`: the comparison.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A short exact sequence of coherent modules. -/
structure CoherentShortExact (S : ShortComplex X.Modules) : Prop where
  shortExact : S.ShortExact
  coherent₁ : Modules.coherent S.X₁
  coherent₂ : Modules.coherent S.X₂
  coherent₃ : Modules.coherent S.X₃

/-- A property of modules that holds for zero, passes to retracts among coherent modules, and
holds for all three terms of a short exact sequence of coherent modules as soon as it holds for
two. -/
structure IsExactClass (P : ObjectProperty X.Modules) : Prop where
  of_isZero : ∀ M, IsZero M → P M
  of_retract : ∀ {M N : X.Modules} (i : N ⟶ M) (r : M ⟶ N), i ≫ r = 𝟙 N →
    coherent M → coherent N → P M → P N
  middle : ∀ {S : ShortComplex X.Modules}, CoherentShortExact S → P S.X₁ → P S.X₃ → P S.X₂
  right : ∀ {S : ShortComplex X.Modules}, CoherentShortExact S → P S.X₁ → P S.X₂ → P S.X₃
  left : ∀ {S : ShortComplex X.Modules}, CoherentShortExact S → P S.X₂ → P S.X₃ → P S.X₁

/-- The kernel, a map and its cokernel form two short exact sequences through the image. -/
theorem coherentShortExact_image [IsLocallyNoetherian X] {A B : X.Modules} (a : A ⟶ B)
    (hA : coherent A) (hB : coherent B) :
    CoherentShortExact (ShortComplex.mk (kernel.ι a) (Abelian.factorThruImage a) (by
      rw [← cancel_mono (Abelian.image.ι a), Category.assoc, Abelian.image.fac,
        kernel.condition, zero_comp])) ∧
      CoherentShortExact (ShortComplex.mk (Abelian.image.ι a) (cokernel.π a)
        (kernel.condition _)) := by
  have := hA.1
  have := hB.1
  exact ⟨⟨{ exact := ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {T} k hk =>
        ⟨kernel.lift a k (by rw [← Abelian.image.fac a, ← Category.assoc, hk, zero_comp]),
          kernel.lift_ι ..⟩) }, coherent_kernel a hA, hA, coherent_image a hA hB⟩,
    ⟨{ exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) },
      coherent_image a hA hB, hB, coherent_cokernel a hB⟩⟩

/-- A map whose kernel and cokernel have the property transports it. -/
theorem IsExactClass.iff_of_hom [IsLocallyNoetherian X] {P : ObjectProperty X.Modules}
    (hP : IsExactClass P) {A B : X.Modules} (a : A ⟶ B) (hA : coherent A) (hB : coherent B)
    (hK : P (kernel a)) (hC : P (cokernel a)) : P A ↔ P B := by
  obtain ⟨c₁, c₂⟩ := coherentShortExact_image a hA hB
  exact ⟨fun h => hP.middle c₂ (hP.right c₁ hK h) hC,
    fun h => hP.middle c₁ hK (hP.left c₂ h hC)⟩

/-- The pairs of a vertex of a two-term product. -/
abbrev pairFamily (A B : X.Modules) : ULift.{u} Bool → X.Modules :=
  fun b => match b.down with
    | true => A
    | false => B

variable [IsLocallyNoetherian X] {P : ObjectProperty X.Modules} (hP : IsExactClass P)
  {W : Closeds X}
  (IH : ∀ M : X.Modules, coherent M → ∀ W' < W, SupportedIn M (W' : Set X) → P M)
  {η : X} (hη : η ∈ W)
include hP IH hη

omit [IsLocallyNoetherian X] hP in
/-- A coherent module supported in `W` that vanishes at a point of `W` is covered by the
induction hypothesis. -/
theorem of_isZeroAt {C : X.Modules} (hC : coherent C) (hsupp : SupportedIn C (W : Set X))
    (h : IsZeroAt C η) : P C := by
  obtain ⟨V, hηV, hV⟩ := exists_isOpen_forall_isZeroAt hC h
  let W' : Closeds X := ⟨(W : Set X) ∩ (V : Set X)ᶜ, W.isClosed.inter V.2.isClosed_compl⟩
  have hlt : W' < W := by
    refine lt_of_le_of_ne (fun x hx => hx.1) fun e => ?_
    have : η ∈ (W' : Set X) := by rw [e]; exact hη
    exact this.2 hηV
  refine IH C hC W' hlt fun x hx => ?_
  by_cases hxW : x ∈ (W : Set X)
  · exact hV x (by_contra fun hxV => hx ⟨hxW, hxV⟩)
  · exact hsupp x hxW

/-- A map of coherent modules supported in `W` whose kernel and cokernel vanish at a point of `W`
transports the property in both directions. -/
theorem IsExactClass.iff_of_isZeroAt {A B : X.Modules} (hA : coherent A) (hB : coherent B)
    (hAW : SupportedIn A (W : Set X)) (hBW : SupportedIn B (W : Set X)) (a : A ⟶ B)
    (hker : IsZeroAt (kernel a) η) (hcok : IsZeroAt (cokernel a) η) : P A ↔ P B := by
  have := hA.1
  have := hB.1
  have hK := coherent_kernel a hA
  have hC := coherent_cokernel a hB
  have := hK.1
  have := hC.1
  exact hP.iff_of_hom a hA hB (of_isZeroAt IH hη hK (hAW.of_mono (kernel.ι a)) hker)
    (of_isZeroAt IH hη hC (hBW.of_epi (cokernel.π a)) hcok)

/-- Coherent modules supported in `W`, whose sections over an affine open around a point of `W`
are related by a map bijective at that point, share the property. -/
theorem IsExactClass.iff_of_linearMap {A B : X.Modules} (hA : coherent A) (hB : coherent B)
    (hAW : SupportedIn A (W : Set X)) (hBW : SupportedIn B (W : Set X))
    {V : X.Opens} (hV : IsAffineOpen V) (hηV : η ∈ V) (φ : Γ(A, V) →ₗ[Γ(X, V)] Γ(B, V))
    (hker : ∀ x, φ x = 0 → ∃ s ∉ (hV.primeIdealOf ⟨η, hηV⟩).asIdeal, s • x = 0)
    (hcok : ∀ y, ∃ s ∉ (hV.primeIdealOf ⟨η, hηV⟩).asIdeal, ∃ x, φ x = s • y) : P A ↔ P B := by
  set p := (hV.primeIdealOf ⟨η, hηV⟩).asIdeal with hp
  let Pf := pairFamily A B
  have hPf : ∀ b, coherent (Pf b) := by
    rintro ⟨⟨⟩⟩
    exacts [hB, hA]
  have (b : ULift.{u} Bool) := (hPf b).1
  have hprod := coherent_pi Pf hPf
  have := hprod.1
  let π₁ : ∏ᶜ Pf ⟶ A := Pi.π Pf ⟨true⟩
  let π₂ : ∏ᶜ Pf ⟶ B := Pi.π Pf ⟨false⟩
  let S := LinearMap.ker (φ ∘ₗ π₁.appLinearMap V - π₂.appLinearMap V)
  obtain ⟨E, ι, hι, hE, hES⟩ := exists_coherent_subobject hprod hV S
  have := hE.1
  have := hA.1
  have := hB.1
  have hEW : SupportedIn E (W : Set X) := by
    refine SupportedIn.of_mono ι fun x hx => isZeroAt_pi Pf ?_
    rintro ⟨⟨⟩⟩
    exacts [hBW x hx, hAW x hx]
  let a := ι ≫ π₁
  let b := ι ≫ π₂
  have hab (z : Γ(E, V)) : φ (a.app V z) = b.app V z := by
    have := LinearMap.mem_ker.mp ((hES (ι.app V z)).mpr ⟨z, rfl⟩)
    simpa [a, b, sub_eq_zero] using this
  have ha_inj (z : Γ(E, V)) (hz : a.app V z = 0) : z = 0 := by
    apply app_injective_of_mono ι V
    rw [map_zero]
    refine pi_ext Pf V ?_
    rintro ⟨⟨⟩⟩
    · have := hab z
      rw [hz, map_zero] at this
      rw [map_zero]
      exact this.symm
    · rw [map_zero]
      exact hz
  let inA : A ⟶ ∏ᶜ Pf := Pi.lift fun c => match c with
    | ⟨true⟩ => 𝟙 A
    | ⟨false⟩ => 0
  let inB : B ⟶ ∏ᶜ Pf := Pi.lift fun c => match c with
    | ⟨true⟩ => 0
    | ⟨false⟩ => 𝟙 B
  have h11 : inA ≫ π₁ = 𝟙 A := Pi.lift_π _ _
  have h12 : inA ≫ π₂ = 0 := Pi.lift_π _ _
  have h21 : inB ≫ π₁ = 0 := Pi.lift_π _ _
  have h22 : inB ≫ π₂ = 𝟙 B := Pi.lift_π _ _
  have ha_surj (x : Γ(A, V)) : ∃ z, a.app V z = x := by
    let w : Γ(∏ᶜ Pf, V) := inA.app V x + inB.app V (φ x)
    have e1 : π₁.app V w = x := by
      simp only [w, map_add, ← ConcreteCategory.comp_apply, ← Hom.comp_app, h11, h21]
      simp
    have e2 : π₂.app V w = φ x := by
      simp only [w, map_add, ← ConcreteCategory.comp_apply, ← Hom.comp_app, h12, h22]
      simp
    obtain ⟨z, hz⟩ := (hES w).mp (by simp [S, e1, e2])
    exact ⟨z, by simp [a, hz, e1]⟩
  have := isQuasicoherent_kernel a
  have := isQuasicoherent_kernel b
  have := isQuasicoherent_cokernel a
  have := isQuasicoherent_cokernel b
  have hκ {T : X.Modules} (f : E ⟶ T) (k : Γ(kernel f, V)) :
      f.app V ((kernel.ι f).app V k) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition]
    rfl
  have hγ {T : X.Modules} (f : E ⟶ T) (z : Γ(E, V)) :
      (cokernel.π f).app V (f.app V z) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, cokernel.condition]
    rfl
  have hone : (1 : Γ(X, V)) ∉ p := fun h => (hV.primeIdealOf ⟨η, hηV⟩).isPrime.one_notMem h
  have h1 : P E ↔ P A := by
    refine IsExactClass.iff_of_isZeroAt hP IH hη hE hA hEW hAW a ?_ ?_
    · rw [isZeroAt_iff_notMem_support hV hηV, Module.notMem_support_iff']
      refine fun k => ⟨1, hone, ?_⟩
      rw [one_smul]
      apply app_injective_of_mono (kernel.ι a) V
      rw [map_zero]
      exact ha_inj _ (hκ a k)
    · rw [isZeroAt_iff_notMem_support hV hηV, Module.notMem_support_iff']
      refine fun y => ⟨1, hone, ?_⟩
      obtain ⟨x, rfl⟩ := app_surjective_of_epi hV (cokernel.π a) y
      obtain ⟨z, rfl⟩ := ha_surj x
      rw [one_smul, hγ]
  have h2 : P E ↔ P B := by
    refine IsExactClass.iff_of_isZeroAt hP IH hη hE hB hEW hBW b ?_ ?_
    · rw [isZeroAt_iff_notMem_support hV hηV, Module.notMem_support_iff']
      intro k
      obtain ⟨s, hs, hsk⟩ := hker _ ((hab _).trans (hκ b k))
      refine ⟨s, hs, app_injective_of_mono (kernel.ι b) V ?_⟩
      rw [map_zero, Hom.app_smul]
      apply ha_inj
      rw [Hom.app_smul, hsk]
    · rw [isZeroAt_iff_notMem_support hV hηV, Module.notMem_support_iff']
      intro y
      obtain ⟨w, rfl⟩ := app_surjective_of_epi hV (cokernel.π b) y
      obtain ⟨s, hs, x, hx⟩ := hcok w
      obtain ⟨z, rfl⟩ := ha_surj x
      refine ⟨s, hs, ?_⟩
      rw [← Hom.app_smul, ← hx, hab, hγ]
  exact h1.symm.trans h2

end AlgebraicGeometry.Scheme.Modules
